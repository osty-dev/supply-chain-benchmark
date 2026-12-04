------------------- MODULE CampaignRunControlAndApprovalSession -------------------
EXTENDS Naturals, FiniteSets

CONSTANTS Operators, Tier0Waves

MaxWave == 3
Waves == 1..MaxWave
GateWaves == 2..MaxWave
Sids == 1..3
RequiredApprovals == 2
TwoPersonRule == 2

ASSUME Tier0Waves \subseteq GateWaves /\ Cardinality(Operators) >= TwoPersonRule

ApprovalHolds == {"TARGET_FAILED", "KILL_SWITCH_HALT"}
HoldReasons == ApprovalHolds \cup {"OPERATOR_PAUSE"}
SessionStates == {"NONE", "AWAITING", "APPROVED", "EXPIRED"}
MainSteps == {"executing", "atGate", "entered", "armed", "writing", "waiting", "finished"}
YieldPoints == {"executing", "writing", "waiting", "finished"}
GateSteps == {"entered", "armed", "writing", "waiting"}

VARIABLES pc, wave, reasons, haltSeen,
          session, sessionWave, sessionReasons, approvers, waveApproval, nextSid,
          signed,
          everAwaited, left, counted, countedTokens, settles, pauseClearedBy, haltClearedBy

controlVars == <<pc, wave, reasons, haltSeen>>
sessionVars == <<session, sessionWave, sessionReasons, approvers, waveApproval, nextSid>>
historyVars == <<left, counted, countedTokens, settles, pauseClearedBy, haltClearedBy>>
vars == <<controlVars, sessionVars, signed, everAwaited, historyVars>>

Scope(s) == [wave |-> sessionWave[s], ordinal |-> s, holds |-> sessionReasons[s]]
Token(op, s) == [op |-> op, minted |-> s, scope |-> Scope(s)]
Tokens == [op : Operators, minted : Sids, scope : [wave : {0} \cup GateWaves, ordinal : {0} \cup Sids, holds : SUBSET HoldReasons]]

TypeOK ==
    /\ pc \in MainSteps /\ wave \in Waves /\ reasons \subseteq HoldReasons /\ haltSeen \in BOOLEAN
    /\ session \in [Sids -> SessionStates]
    /\ sessionWave \in [Sids -> {0} \cup GateWaves]
    /\ sessionReasons \in [Sids -> SUBSET HoldReasons]
    /\ signed \subseteq Tokens
    /\ countedTokens \in [Sids -> SUBSET Tokens]
    /\ approvers \in [Sids -> SUBSET Operators]
    /\ waveApproval \in {0} \cup Sids
    /\ nextSid \in 1..(Cardinality(Sids) + 1)
    /\ everAwaited \subseteq GateWaves /\ left \subseteq GateWaves
    /\ counted \subseteq (Sids \X GateWaves \X SessionStates)
    /\ settles \in [Sids -> 0..2]
    /\ pauseClearedBy \subseteq {"Approve", "Resume"} /\ haltClearedBy \subseteq {"Approve", "Resume"}

Init ==
    /\ pc = "executing" /\ wave = 1 /\ reasons = {} /\ haltSeen = FALSE
    /\ session = [s \in Sids |-> "NONE"]
    /\ sessionWave = [s \in Sids |-> 0]
    /\ sessionReasons = [s \in Sids |-> {}]
    /\ signed = {}
    /\ countedTokens = [s \in Sids |-> {}]
    /\ approvers = [s \in Sids |-> {}]
    /\ waveApproval = 0 /\ nextSid = 1
    /\ everAwaited = {} /\ left = {} /\ counted = {}
    /\ settles = [s \in Sids |-> 0]
    /\ pauseClearedBy = {} /\ haltClearedBy = {}

GateHeld == pc \in GateSteps
MainYielded == pc \in YieldPoints
AwaitsApprovalFor(w) == GateHeld /\ wave = w /\ reasons \cap ApprovalHolds # {}
AwaitedWave == IF GateHeld /\ reasons \cap ApprovalHolds # {} THEN wave ELSE 0
SessionOpen == waveApproval # 0 /\ session[waveApproval] = "AWAITING"
DualControl(s) == sessionWave[s] \in Tier0Waves
Released == reasons = {}

RecordAwaiting ==
    everAwaited' = everAwaited \cup {w \in GateWaves : pc' \in GateSteps /\ wave' = w /\ reasons' \cap ApprovalHolds # {}}

RecordClears(label) ==
    /\ pauseClearedBy' = IF "OPERATOR_PAUSE" \in reasons \ reasons' THEN pauseClearedBy \cup {label} ELSE pauseClearedBy
    /\ haltClearedBy' = IF (reasons \cap ApprovalHolds) \ reasons' # {} THEN haltClearedBy \cup {label} ELSE haltClearedBy

Settle(s, to) ==
    /\ session' = [session EXCEPT ![s] = to]
    /\ settles' = [settles EXCEPT ![s] = IF @ < 2 THEN @ + 1 ELSE @]

ApproveControl(w) == reasons' = IF AwaitsApprovalFor(w) THEN reasons \ ApprovalHolds ELSE reasons

Arm ==
    IF AwaitsApprovalFor(wave) /\ ~SessionOpen /\ nextSid \in Sids
    THEN /\ session' = [session EXCEPT ![nextSid] = "AWAITING"]
         /\ sessionWave' = [sessionWave EXCEPT ![nextSid] = wave]
         /\ sessionReasons' = [sessionReasons EXCEPT ![nextSid] = reasons]
         /\ waveApproval' = nextSid
         /\ nextSid' = nextSid + 1
         /\ UNCHANGED approvers
    ELSE UNCHANGED sessionVars

Admits(s, op) == op \notin approvers[s] /\ session[s] = "AWAITING"
VerifiesFor(tok, s) == tok.scope = Scope(s)

CountAttestation(s, tok, w) ==
    LET op == tok.op
        verified == VerifiesFor(tok, s)
        nextApprovers == IF verified /\ Admits(s, op) THEN approvers[s] \cup {op} ELSE approvers[s]
        proceeds == verified /\ op \in nextApprovers
        quorate == proceeds /\ Cardinality(nextApprovers) >= RequiredApprovals
    IN /\ approvers' = [approvers EXCEPT ![s] = nextApprovers]
       /\ counted' = IF proceeds THEN counted \cup {<<s, w, session[s]>>} ELSE counted
       /\ countedTokens' = IF verified /\ Admits(s, op) THEN [countedTokens EXCEPT ![s] = @ \cup {tok}] ELSE countedTokens
       /\ IF quorate
          THEN /\ IF session[s] = "AWAITING" THEN Settle(s, "APPROVED") ELSE UNCHANGED <<session, settles>>
               /\ ApproveControl(w)
          ELSE UNCHANGED <<session, settles, reasons>>
       /\ RecordClears("Approve")
       /\ UNCHANGED <<pc, wave, haltSeen, sessionWave, sessionReasons, waveApproval, nextSid, left>>

ExecuteWave(failed) ==
    /\ pc = "executing"
    /\ reasons' = IF failed THEN reasons \cup {"TARGET_FAILED"} ELSE reasons
    /\ IF wave = MaxWave
       THEN pc' = "finished" /\ wave' = wave
       ELSE pc' = "atGate" /\ wave' = wave + 1
    /\ UNCHANGED <<haltSeen, sessionVars, signed, historyVars>>
    /\ RecordAwaiting

EnterGate ==
    /\ pc = "atGate"
    /\ pc' = IF reasons = {} THEN "executing" ELSE "entered"
    /\ UNCHANGED <<wave, reasons, haltSeen, sessionVars, signed, historyVars>>
    /\ RecordAwaiting

OpenSession ==
    /\ \/ pc = "entered" /\ pc' = "armed"
       \/ pc = "waiting" /\ AwaitsApprovalFor(wave) /\ ~SessionOpen /\ pc' = pc
    /\ Arm
    /\ UNCHANGED <<wave, reasons, haltSeen, signed, historyVars>>
    /\ RecordAwaiting

StatusWriteStarts ==
    /\ pc = "armed" /\ pc' = "writing"
    /\ UNCHANGED <<wave, reasons, haltSeen, sessionVars, signed, historyVars>>
    /\ RecordAwaiting

StatusWriteCompletes ==
    /\ pc = "writing" /\ pc' = "waiting"
    /\ UNCHANGED <<wave, reasons, haltSeen, sessionVars, signed, historyVars>>
    /\ RecordAwaiting

ApprovalRefused(w) == ~AwaitsApprovalFor(w) \/ ~SessionOpen

SingleApproval(w) ==
    /\ IF SessionOpen THEN Settle(waveApproval, "APPROVED") ELSE UNCHANGED <<session, settles>>
    /\ counted' = IF SessionOpen THEN counted \cup {<<waveApproval, w, session[waveApproval]>>} ELSE counted
    /\ ApproveControl(w)
    /\ RecordClears("Approve")
    /\ UNCHANGED <<pc, wave, haltSeen, sessionWave, sessionReasons, approvers, waveApproval, nextSid, left, countedTokens>>

Sign(op) ==
    /\ SessionOpen /\ DualControl(waveApproval)
    /\ Token(op, waveApproval) \notin signed
    /\ signed' = signed \cup {Token(op, waveApproval)}
    /\ UNCHANGED <<controlVars, sessionVars, everAwaited, historyVars>>

ApproveSignal(op, tok, w) ==
    /\ MainYielded
    /\ tok \in signed /\ tok.op = op
    /\ IF ApprovalRefused(w)
       THEN UNCHANGED <<controlVars, sessionVars, historyVars>>
       ELSE IF waveApproval # 0 /\ DualControl(waveApproval)
            THEN CountAttestation(waveApproval, tok, w)
            ELSE SingleApproval(w)
    /\ UNCHANGED signed
    /\ RecordAwaiting

SingleApproveSignal(w) ==
    /\ MainYielded
    /\ ~(waveApproval # 0 /\ DualControl(waveApproval))
    /\ IF ApprovalRefused(w)
       THEN UNCHANGED <<controlVars, sessionVars, historyVars>>
       ELSE SingleApproval(w)
    /\ UNCHANGED signed
    /\ RecordAwaiting

AttestSignal(tok) ==
    /\ MainYielded
    /\ tok \in signed
    /\ IF AwaitedWave = 0 \/ ~SessionOpen \/ ~DualControl(waveApproval)
       THEN UNCHANGED <<controlVars, sessionVars, historyVars>>
       ELSE CountAttestation(waveApproval, tok, AwaitedWave)
    /\ UNCHANGED signed
    /\ RecordAwaiting

Pause ==
    /\ MainYielded /\ pc # "finished"
    /\ "OPERATOR_PAUSE" \notin reasons
    /\ reasons' = reasons \cup {"OPERATOR_PAUSE"}
    /\ UNCHANGED <<pc, wave, haltSeen, sessionVars, signed, historyVars>>
    /\ RecordAwaiting

Resume ==
    /\ MainYielded /\ pc # "finished"
    /\ "OPERATOR_PAUSE" \in reasons
    /\ reasons' = reasons \ {"OPERATOR_PAUSE"}
    /\ RecordClears("Resume")
    /\ UNCHANGED <<pc, wave, haltSeen, sessionVars, signed, left, counted, countedTokens, settles>>
    /\ RecordAwaiting

KillSwitchHalt ==
    /\ MainYielded /\ pc # "finished" /\ ~haltSeen
    /\ reasons' = reasons \cup {"KILL_SWITCH_HALT"}
    /\ haltSeen' = TRUE
    /\ UNCHANGED <<pc, wave, sessionVars, signed, historyVars>>
    /\ RecordAwaiting

CloseWaveApproval ==
    IF SessionOpen THEN Settle(waveApproval, "EXPIRED") ELSE UNCHANGED <<session, settles>>

LeaveGate ==
    /\ pc = "waiting" /\ Released
    /\ CloseWaveApproval
    /\ left' = left \cup {wave}
    /\ pc' = "executing"
    /\ UNCHANGED <<wave, reasons, haltSeen, sessionWave, sessionReasons, approvers, waveApproval, nextSid, signed, counted, countedTokens, pauseClearedBy, haltClearedBy>>
    /\ RecordAwaiting

Next ==
    \/ \E failed \in BOOLEAN : ExecuteWave(failed)
    \/ EnterGate \/ OpenSession \/ StatusWriteStarts \/ StatusWriteCompletes
    \/ \E op \in Operators : Sign(op)
    \/ \E op \in Operators, tok \in signed, w \in GateWaves : ApproveSignal(op, tok, w)
    \/ \E w \in GateWaves : SingleApproveSignal(w)
    \/ \E tok \in signed : AttestSignal(tok)
    \/ Pause \/ Resume \/ KillSwitchHalt
    \/ LeaveGate

Spec == Init /\ [][Next]_vars

SessionSettlesOnce == \A s \in Sids : settles[s] <= 1

ApprovalCountsOnlyOnTheWavesOpenSession ==
    \A c \in counted : sessionWave[c[1]] = c[2] /\ c[3] = "AWAITING"

Tier0GateReleasedOnlyByQuorum ==
    \A w \in Tier0Waves : w \in left /\ w \in everAwaited =>
        \E s \in Sids : sessionWave[s] = w /\ session[s] = "APPROVED" /\ Cardinality(approvers[s]) >= TwoPersonRule

DualControlSessionApprovedOnlyByTokensMintedForIt ==
    \A s \in Sids : session[s] = "APPROVED" /\ DualControl(s) =>
        Cardinality({tok.op : tok \in {t \in countedTokens[s] : t.minted = s}}) >= TwoPersonRule

ApprovalNeverClearsPause == "Approve" \notin pauseClearedBy

ResumeNeverClearsHalt == "Resume" \notin haltClearedBy
=====================================================================================
