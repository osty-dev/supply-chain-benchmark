------------------------------ MODULE OfflineAuditSync ------------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS Entries, MaxTransientFailures, MaxDeactivations

AuditStates == {"NONE", "PENDING", "SYNCED", "REJECTED"}
Settled == {"SYNCED", "REJECTED"}
SyncEdges == {<<"NONE", "PENDING">>, <<"PENDING", "SYNCED">>, <<"PENDING", "REJECTED">>}
LinkStates == {"DISCONNECTED", "CONNECTING", "HANDSHAKING", "CONNECTED"}
LinkEdges == {
    <<"DISCONNECTED", "CONNECTING">>,
    <<"CONNECTING", "HANDSHAKING">>,
    <<"CONNECTING", "DISCONNECTED">>,
    <<"HANDSHAKING", "CONNECTED">>,
    <<"HANDSHAKING", "DISCONNECTED">>,
    <<"CONNECTED", "DISCONNECTED">>
}
TransientClasses == {"RETRYABLE", "UNSPECIFIED"}
AckOutcomes == {"NONE", "ACK", "PERMANENT"} \cup TransientClasses

VARIABLES audit, link, inFlight, requests, acks, intrinsicallyInvalid, identityActive, deactivations, transientFailures, ledger

edgeVars == <<audit, link, inFlight>>
identityVars == <<identityActive, deactivations>>
planeVars == <<requests, acks, intrinsicallyInvalid, identityVars, transientFailures, ledger>>
vars == <<edgeVars, planeVars>>

TypeOK ==
    /\ audit \in [Entries -> AuditStates]
    /\ link \in LinkStates
    /\ inFlight \subseteq Entries
    /\ requests \subseteq Entries
    /\ acks \in [Entries -> AckOutcomes]
    /\ intrinsicallyInvalid \in [Entries -> BOOLEAN]
    /\ identityActive \in BOOLEAN
    /\ deactivations \in 0..MaxDeactivations
    /\ transientFailures \in 0..MaxTransientFailures
    /\ ledger \subseteq Entries

SyncEdgeTaken(e) == \E x \in Entries : <<audit[x], audit'[x]>> = e

LinkEdgeTaken(e) == <<link, link'>> = e

Init ==
    /\ audit = [e \in Entries |-> "NONE"]
    /\ link = "DISCONNECTED"
    /\ inFlight = {}
    /\ requests = {}
    /\ acks = [e \in Entries |-> "NONE"]
    /\ intrinsicallyInvalid \in [Entries -> BOOLEAN]
    /\ identityActive = TRUE
    /\ deactivations = 0
    /\ transientFailures = 0
    /\ ledger = {}

Append(e) ==
    /\ audit[e] = "NONE"
    /\ audit' = [audit EXCEPT ![e] = "PENDING"]
    /\ UNCHANGED <<link, inFlight, planeVars>>

MoveLink(next) ==
    /\ <<link, next>> \in LinkEdges
    /\ link' = next
    /\ UNCHANGED <<audit, inFlight, planeVars>>

BeginConnect == MoveLink("CONNECTING")
OpenStream == link = "CONNECTING" /\ MoveLink("HANDSHAKING")
ReceiveWelcome == link = "HANDSHAKING" /\ identityActive /\ MoveLink("CONNECTED")
HandshakeFails == link \in {"CONNECTING", "HANDSHAKING"} /\ MoveLink("DISCONNECTED")

Disconnect ==
    /\ link = "CONNECTED"
    /\ link' = "DISCONNECTED"
    /\ inFlight' = {}
    /\ requests' = {}
    /\ acks' = [e \in Entries |-> "NONE"]
    /\ UNCHANGED <<audit, intrinsicallyInvalid, identityVars, transientFailures, ledger>>

Flush(e) ==
    /\ link = "CONNECTED"
    /\ audit[e] = "PENDING"
    /\ e \notin inFlight
    /\ inFlight' = inFlight \cup {e}
    /\ requests' = requests \cup {e}
    /\ UNCHANGED <<audit, link, acks, intrinsicallyInvalid, identityVars, transientFailures, ledger>>

AnswerDefinitively(e) ==
    /\ link = "CONNECTED"
    /\ e \in requests
    /\ acks[e] = "NONE"
    /\ requests' = requests \ {e}
    /\ CASE ~identityActive ->
              /\ acks' = [acks EXCEPT ![e] = "RETRYABLE"]
              /\ UNCHANGED ledger
         [] e \in ledger \/ ~intrinsicallyInvalid[e] ->
              /\ ledger' = ledger \cup {e}
              /\ acks' = [acks EXCEPT ![e] = "ACK"]
         [] OTHER ->
              /\ acks' = [acks EXCEPT ![e] = "PERMANENT"]
              /\ UNCHANGED ledger
    /\ UNCHANGED <<edgeVars, intrinsicallyInvalid, identityVars, transientFailures>>

AnswerTransiently(e, class) ==
    /\ link = "CONNECTED"
    /\ e \in requests
    /\ acks[e] = "NONE"
    /\ requests' = requests \ {e}
    /\ transientFailures < MaxTransientFailures
    /\ transientFailures' = transientFailures + 1
    /\ acks' = [acks EXCEPT ![e] = class]
    /\ UNCHANGED <<edgeVars, intrinsicallyInvalid, identityVars, ledger>>

Register ==
    /\ ~identityActive
    /\ identityActive' = TRUE
    /\ UNCHANGED <<edgeVars, requests, acks, intrinsicallyInvalid, deactivations, transientFailures, ledger>>

Deactivate ==
    /\ identityActive
    /\ deactivations < MaxDeactivations
    /\ identityActive' = FALSE
    /\ deactivations' = deactivations + 1
    /\ UNCHANGED <<edgeVars, requests, acks, intrinsicallyInvalid, transientFailures, ledger>>

SettleFromAck(outcome) ==
    CASE outcome = "ACK" -> "SYNCED"
      [] outcome = "PERMANENT" -> "REJECTED"
      [] OTHER -> "PENDING"

ReceiveAck(e) ==
    /\ link = "CONNECTED"
    /\ acks[e] # "NONE"
    /\ audit' = [audit EXCEPT ![e] = IF audit[e] = "PENDING" THEN SettleFromAck(acks[e]) ELSE audit[e]]
    /\ inFlight' = inFlight \ {e}
    /\ acks' = [acks EXCEPT ![e] = "NONE"]
    /\ UNCHANGED <<link, requests, intrinsicallyInvalid, identityVars, transientFailures, ledger>>

Next ==
    \/ \E e \in Entries : Append(e) \/ Flush(e) \/ AnswerDefinitively(e) \/ ReceiveAck(e)
    \/ \E e \in Entries, class \in TransientClasses : AnswerTransiently(e, class)
    \/ BeginConnect \/ OpenStream \/ ReceiveWelcome \/ HandshakeFails \/ Disconnect
    \/ Register \/ Deactivate

Spec ==
    /\ Init
    /\ [][Next]_vars
    /\ SF_vars(BeginConnect)
    /\ SF_vars(OpenStream)
    /\ SF_vars(ReceiveWelcome)
    /\ WF_vars(Register)
    /\ \A e \in Entries : SF_vars(Flush(e))
    /\ \A e \in Entries : SF_vars(AnswerDefinitively(e))
    /\ \A e \in Entries : SF_vars(ReceiveAck(e))

SyncedEntriesAreLedgered == \A e \in Entries : audit[e] = "SYNCED" => e \in ledger

RejectedOnlyOnPermanentVerdict == \A e \in Entries : audit[e] = "REJECTED" => intrinsicallyInvalid[e] /\ e \notin ledger

AuditTransitionsLegal ==
    [][\A e \in Entries : audit'[e] # audit[e] => <<audit[e], audit'[e]>> \in SyncEdges]_audit

OfflineAuditEventuallySettled == \A e \in Entries : audit[e] = "PENDING" ~> audit[e] \in Settled

ValidEntriesEventuallySynced == \A e \in Entries : audit[e] = "PENDING" /\ ~intrinsicallyInvalid[e] ~> audit[e] = "SYNCED"
=====================================================================================
