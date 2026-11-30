------------------------- MODULE EdgeZeroTrustAndKillSwitch -------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS Targets

Confirmed == 3
Severities == 0..Confirmed
Safeties == {"SAFE_STATELESS", "UNSAFE_STATEFUL_MIGRATION"}
Keys == {"contain", "rollback"}
Settled == {"SUCCEEDED", "FAILED", "INTERRUPTED"}
Attestations == {
    [op |-> "alice", valid |-> TRUE, nonce |-> 1],
    [op |-> "alice", valid |-> TRUE, nonce |-> 2],
    [op |-> "bob", valid |-> TRUE, nonce |-> 1],
    [op |-> "bob", valid |-> FALSE, nonce |-> 2]
}

IdempotencyEdges == {<<"IN_PROGRESS", "SUCCEEDED">>, <<"IN_PROGRESS", "FAILED">>, <<"IN_PROGRESS", "INTERRUPTED">>}
LinkEdges == {<<"DISCONNECTED", "CONNECTING">>, <<"CONNECTING", "CONNECTED">>, <<"CONNECTING", "DISCONNECTED">>, <<"CONNECTED", "DISCONNECTED">>}
PhaseEdges == {
    <<"IDLE", "FREEZING">>,
    <<"FREEZING", "RESOLVING_BLAST_RADIUS">>,
    <<"RESOLVING_BLAST_RADIUS", "INSPECTING_ROLLBACK_SAFETY">>,
    <<"INSPECTING_ROLLBACK_SAFETY", "CONTAINING">>,
    <<"CONTAINING", "AWAITING_DUAL_CONTROL">>,
    <<"CONTAINING", "ROLLING_BACK">>,
    <<"CONTAINING", "REPORTING_SECRET_EXPOSURE">>,
    <<"AWAITING_DUAL_CONTROL", "ROLLING_BACK">>,
    <<"ROLLING_BACK", "REPORTING_SECRET_EXPOSURE">>,
    <<"REPORTING_SECRET_EXPOSURE", "DONE">>
}
CommandPhases == {"CONTAINING", "AWAITING_DUAL_CONTROL", "ROLLING_BACK"}
ApprovalPhases == {"AWAITING_DUAL_CONTROL", "ROLLING_BACK"}

VARIABLES verdict, prevVerdict, verdictCause,
          phase, safety, plan, attestations,
          idem, claimedInPolicy, commandScope, claims, executions, rolledBack,
          link, audit

verdictVars == <<verdict, prevVerdict, verdictCause>>
killVars == <<phase, safety, plan, attestations>>
busVars == <<idem, claimedInPolicy, commandScope, claims, executions, rolledBack>>
vars == <<verdictVars, killVars, busVars, link, audit>>

Max(a, b) == IF a >= b THEN a ELSE b

VerifiedAttestations == {x \in attestations : x.valid}
PolicyDualControlSatisfied == Cardinality({a.op : a \in VerifiedAttestations}) >= 2
RollbackPlan == {t \in Targets : plan[t] = "ROLLBACK"}
ContainPlan == {t \in Targets : plan[t] = "CONTAIN"}
BroadRollback == Cardinality(RollbackPlan) > 1

PolicyAllows(key, compliant, scope) ==
    /\ compliant
    /\ key = "rollback" /\ Cardinality(scope) > 1 => PolicyDualControlSatisfied

ScopesFor(key) == IF key = "rollback" THEN {RollbackPlan, Targets} ELSE {ContainPlan}

TypeOK ==
    /\ verdict \in Severities /\ prevVerdict \in Severities
    /\ verdictCause \in {"none", "auto", "override"}
    /\ safety \in [Targets -> Safeties]
    /\ plan \in [Targets -> {"NONE", "ROLLBACK", "CONTAIN"}]
    /\ attestations \subseteq Attestations
    /\ idem \in [Keys -> {"NONE", "IN_PROGRESS"} \cup Settled]
    /\ claimedInPolicy \in [Keys -> BOOLEAN]
    /\ commandScope \in [Keys -> SUBSET Targets]
    /\ claims \in [Keys -> Nat]
    /\ executions \in [Keys -> Nat]
    /\ rolledBack \subseteq Targets
    /\ link \in {"DISCONNECTED", "CONNECTING", "CONNECTED"}
    /\ audit \in [Keys -> {"NONE", "PENDING", "SYNCED"}]

Init ==
    /\ verdict = 0 /\ prevVerdict = 0 /\ verdictCause = "none"
    /\ phase = "IDLE"
    /\ safety \in [Targets -> Safeties]
    /\ plan = [t \in Targets |-> "NONE"]
    /\ attestations = {}
    /\ idem = [k \in Keys |-> "NONE"]
    /\ claimedInPolicy = [k \in Keys |-> FALSE]
    /\ commandScope = [k \in Keys |-> {}]
    /\ claims = [k \in Keys |-> 0]
    /\ executions = [k \in Keys |-> 0]
    /\ rolledBack = {}
    /\ link = "DISCONNECTED"
    /\ audit = [k \in Keys |-> "NONE"]

AutomatedVerdict(v) ==
    /\ phase = "IDLE"
    /\ verdict' = Max(verdict, v)
    /\ prevVerdict' = verdict
    /\ verdictCause' = "auto"
    /\ UNCHANGED <<killVars, busVars, link, audit>>

SignedOverride(v) ==
    /\ phase = "IDLE"
    /\ v < verdict
    /\ verdict' = v
    /\ prevVerdict' = verdict
    /\ verdictCause' = "override"
    /\ UNCHANGED <<killVars, busVars, link, audit>>

MovePhase(next) ==
    /\ <<phase, next>> \in PhaseEdges
    /\ phase' = next

Advance(next) ==
    /\ MovePhase(next)
    /\ UNCHANGED <<verdictVars, safety, plan, attestations, busVars, link, audit>>

Trigger == phase = "IDLE" /\ verdict = Confirmed /\ Advance("FREEZING")
Freeze == phase = "FREEZING" /\ Advance("RESOLVING_BLAST_RADIUS")
ResolveBlastRadius == phase = "RESOLVING_BLAST_RADIUS" /\ Advance("INSPECTING_ROLLBACK_SAFETY")

ChoosePlan ==
    /\ phase = "INSPECTING_ROLLBACK_SAFETY"
    /\ plan' \in [Targets -> {"ROLLBACK", "CONTAIN"}]
    /\ MovePhase("CONTAINING")
    /\ UNCHANGED <<verdictVars, safety, attestations, busVars, link, audit>>

FinishContainment ==
    /\ phase = "CONTAINING"
    /\ ContainPlan = {} \/ idem["contain"] \in Settled
    /\ IF RollbackPlan = {} THEN Advance("REPORTING_SECRET_EXPOSURE")
       ELSE IF BroadRollback THEN Advance("AWAITING_DUAL_CONTROL")
       ELSE Advance("ROLLING_BACK")

GrantDualControl == phase = "AWAITING_DUAL_CONTROL" /\ PolicyDualControlSatisfied /\ Advance("ROLLING_BACK")
FinishRollback == phase = "ROLLING_BACK" /\ idem["rollback"] \in Settled /\ Advance("REPORTING_SECRET_EXPOSURE")
Report == phase = "REPORTING_SECRET_EXPOSURE" /\ Advance("DONE")

Attest(attestation) ==
    /\ phase \in ApprovalPhases
    /\ attestations' = attestations \cup {attestation}
    /\ UNCHANGED <<verdictVars, phase, safety, plan, busVars, link, audit>>

Deliver(key, compliant, scope) ==
    /\ phase \in CommandPhases /\ link = "CONNECTED"
    /\ idem[key] = "NONE"
    /\ PolicyAllows(key, compliant, scope)
    /\ idem' = [idem EXCEPT ![key] = "IN_PROGRESS"]
    /\ claimedInPolicy' = [claimedInPolicy EXCEPT ![key] = PolicyAllows(key, compliant, scope)]
    /\ commandScope' = [commandScope EXCEPT ![key] = scope]
    /\ claims' = [claims EXCEPT ![key] = @ + 1]
    /\ UNCHANGED <<verdictVars, killVars, executions, rolledBack, link, audit>>

RolledBackBy(key) ==
    IF key = "rollback" THEN {t \in commandScope[key] : safety[t] = "SAFE_STATELESS"} ELSE {}

Execute(key) ==
    /\ idem[key] = "IN_PROGRESS" /\ executions[key] < claims[key]
    /\ executions' = [executions EXCEPT ![key] = @ + 1]
    /\ rolledBack' = rolledBack \cup RolledBackBy(key)
    /\ audit' = [audit EXCEPT ![key] = "PENDING"]
    /\ UNCHANGED <<verdictVars, killVars, idem, claimedInPolicy, commandScope, claims, link>>

Complete(key, outcome) ==
    /\ executions[key] > 0
    /\ <<idem[key], outcome>> \in IdempotencyEdges
    /\ outcome # "INTERRUPTED"
    /\ idem' = [idem EXCEPT ![key] = outcome]
    /\ UNCHANGED <<verdictVars, killVars, claimedInPolicy, commandScope, claims, executions, rolledBack, link, audit>>

RecoverInterrupted ==
    /\ \E key \in Keys : idem[key] = "IN_PROGRESS"
    /\ idem' = [k \in Keys |-> IF idem[k] = "IN_PROGRESS" THEN "INTERRUPTED" ELSE idem[k]]
    /\ UNCHANGED <<verdictVars, killVars, claimedInPolicy, commandScope, claims, executions, rolledBack, link, audit>>

MoveLink(next) ==
    /\ <<link, next>> \in LinkEdges
    /\ link' = next
    /\ UNCHANGED <<verdictVars, killVars, busVars, audit>>

BeginConnect == MoveLink("CONNECTING")
CompleteConnect == MoveLink("CONNECTED")
HandshakeFails == link = "CONNECTING" /\ MoveLink("DISCONNECTED")
Disconnect == link = "CONNECTED" /\ MoveLink("DISCONNECTED")

Flush ==
    /\ link = "CONNECTED"
    /\ \E key \in Keys :
        /\ audit[key] = "PENDING"
        /\ audit' = [audit EXCEPT ![key] = "SYNCED"]
    /\ UNCHANGED <<verdictVars, killVars, busVars, link>>

Next ==
    \/ \E v \in Severities : AutomatedVerdict(v) \/ SignedOverride(v)
    \/ Trigger \/ Freeze \/ ResolveBlastRadius \/ ChoosePlan
    \/ FinishContainment \/ GrantDualControl \/ FinishRollback \/ Report
    \/ \E attestation \in Attestations : Attest(attestation)
    \/ \E key \in Keys, compliant \in BOOLEAN : \E scope \in ScopesFor(key) : Deliver(key, compliant, scope)
    \/ \E key \in Keys : Execute(key)
    \/ \E key \in Keys, outcome \in {"SUCCEEDED", "FAILED"} : Complete(key, outcome)
    \/ RecoverInterrupted
    \/ BeginConnect \/ CompleteConnect \/ HandshakeFails \/ Disconnect \/ Flush

Spec ==
    /\ Init
    /\ [][Next]_vars
    /\ SF_vars(BeginConnect)
    /\ SF_vars(CompleteConnect)
    /\ SF_vars(Flush)

NoOutOfPolicyMutation == \A key \in Keys : executions[key] > 0 => claimedInPolicy[key]

NoDuplicateIdempotentExecution == \A key \in Keys : executions[key] <= 1

DistinctValidApprovers == {a.op : a \in {x \in attestations : x.valid}}

BroadRollbackRequiresTwoDistinctValidApprovals ==
    executions["rollback"] > 0 /\ Cardinality(commandScope["rollback"]) > 1 => Cardinality(DistinctValidApprovers) >= 2

NoBlindRollbackOnStatefulMigration == \A t \in rolledBack : safety[t] = "SAFE_STATELESS"

ConfirmedMaliciousNeverAutoDowngraded ==
    prevVerdict = Confirmed /\ verdict < Confirmed => verdictCause = "override"

OfflineAuditEventuallyFlushed == \A key \in Keys : audit[key] = "PENDING" ~> audit[key] = "SYNCED"
=====================================================================================
