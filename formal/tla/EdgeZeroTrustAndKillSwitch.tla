------------------------- MODULE EdgeZeroTrustAndKillSwitch -------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS Targets, RequireDualControlForBroadRollback

ASSUME RequireDualControlForBroadRollback \in BOOLEAN

Confirmed == 3
Severities == 0..Confirmed
Safeties == {"SAFE_STATELESS", "UNSAFE_STATEFUL_MIGRATION"}
Classes == {"TIER0", "PROD", "NONPROD"}
PullRequestStates == {"OPEN", "MERGED", "DEPLOYED"}
Keys == {"contain", "rollback1", "rollback2"}
RollbackKeys == Keys \ {"contain"}
Settled == {"SUCCEEDED", "FAILED", "INTERRUPTED"}
OneTarget == CHOOSE t \in Targets : TRUE
Attestations == {
    [op |-> "alice", valid |-> TRUE, nonce |-> 1, scope |-> Targets],
    [op |-> "alice", valid |-> TRUE, nonce |-> 2, scope |-> {OneTarget}],
    [op |-> "bob", valid |-> TRUE, nonce |-> 1, scope |-> Targets],
    [op |-> "bob", valid |-> FALSE, nonce |-> 2, scope |-> Targets]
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
          phase, safety, class, plan, attestations, inventory, allowSingle,
          idem, claimedInPolicy, commandScope, claims, executions, rolledBack, claimedClass, storedRollbacks,
          link, audit,
          pr, landedFrozen

verdictVars == <<verdict, prevVerdict, verdictCause>>
killVars == <<phase, safety, class, plan, attestations, inventory, allowSingle>>
busVars == <<idem, claimedInPolicy, commandScope, claims, executions, rolledBack, claimedClass, storedRollbacks>>
campaignVars == <<pr, landedFrozen>>
vars == <<verdictVars, killVars, busVars, link, audit, campaignVars>>

Max(a, b) == IF a >= b THEN a ELSE b

VerifiedAttestations(S) == {x \in attestations : x.valid /\ S \subseteq x.scope}
PolicyDualControlSatisfied(S) == Cardinality({a.op : a \in VerifiedAttestations(S)}) >= 2
RollbackPlan == {t \in Targets : plan[t] = "ROLLBACK"}
ContainPlan == {t \in Targets : plan[t] = "CONTAIN"}

ClassRank(c) == CASE c = "NONPROD" -> 0 [] c = "PROD" -> 1 [] OTHER -> 2
MaxClass(a, b) == IF ClassRank(a) >= ClassRank(b) THEN a ELSE b
InventoryClass(t) == IF inventory[t] = "UNKNOWN" THEN "TIER0" ELSE inventory[t]
LabelledClass(labels, t) == MaxClass(labels[t], InventoryClass(t))
EdgeClass(key, t) == LabelledClass(claimedClass[key], t)
StoredBy(t) == {k \in RollbackKeys : t \in commandScope[k]}
StoredClass(t) ==
    IF \E k \in StoredBy(t) : EdgeClass(k, t) = "TIER0" THEN "TIER0"
    ELSE IF \E k \in StoredBy(t) : EdgeClass(k, t) = "PROD" THEN "PROD"
    ELSE "NONPROD"
CumulativeClass(t, scope, labels) ==
    IF t \in scope /\ t \in storedRollbacks THEN MaxClass(LabelledClass(labels, t), StoredClass(t))
    ELSE IF t \in scope THEN LabelledClass(labels, t)
    ELSE StoredClass(t)

GateTreatsAsBroad(scope, labels) ==
    LET cumulative == storedRollbacks \cup scope
        production == {t \in cumulative : CumulativeClass(t, scope, labels) # "NONPROD"}
    IN \/ \E t \in cumulative : CumulativeClass(t, scope, labels) = "TIER0"
       \/ Cardinality(production) > 1
       \/ Cardinality(production) = 1 /\ ~allowSingle
ApprovalScope(scope) == scope \cup {t \in storedRollbacks : StoredClass(t) # "NONPROD"}

PolicyAllows(key, compliant, scope, labels) ==
    /\ compliant
    /\ key \in RollbackKeys /\ RequireDualControlForBroadRollback /\ GateTreatsAsBroad(scope, labels) => PolicyDualControlSatisfied(ApprovalScope(scope))

PlanProduction == {t \in RollbackPlan : class[t] # "NONPROD"}
WorkflowRequiresDualControl ==
    \/ \E t \in RollbackPlan : class[t] = "TIER0"
    \/ Cardinality(PlanProduction) > 1
    \/ Cardinality(PlanProduction) = 1 /\ ~allowSingle

FreezeReachedEveryEdge == phase \notin {"IDLE", "FREEZING"}
EdgeHoldsFreeze == FreezeReachedEveryEdge

ClassProfiles(p) ==
    LET rollback == {t \in Targets : p[t] = "ROLLBACK"}
        lead == CHOOSE t \in Targets : p[t] = "ROLLBACK"
        followers(c) == IF c[lead] = "TIER0" THEN {"NONPROD"} ELSE {"PROD", "NONPROD"}
    IN IF rollback = {}
       THEN {[t \in Targets |-> "NONPROD"]}
       ELSE {c \in [Targets -> Classes] :
                /\ c[lead] \in {"TIER0", "PROD"}
                /\ \A t \in rollback \ {lead} : c[t] \in followers(c)
                /\ \A t \in Targets \ rollback : c[t] = "NONPROD"}

ScopesFor(key) == IF key \in RollbackKeys THEN (SUBSET Targets) \ {{}} ELSE {ContainPlan}
NoLabels == [t \in Targets |-> "NONPROD"]
LabelsFor(key) == IF key \in RollbackKeys THEN [Targets -> Classes] ELSE {NoLabels}

TypeOK ==
    /\ verdict \in Severities /\ prevVerdict \in Severities
    /\ verdictCause \in {"none", "auto", "override"}
    /\ safety \in [Targets -> Safeties]
    /\ class \in [Targets -> Classes]
    /\ plan \in [Targets -> {"NONE", "ROLLBACK", "CONTAIN"}]
    /\ attestations \subseteq Attestations
    /\ inventory \in [Targets -> Classes \cup {"UNKNOWN"}]
    /\ allowSingle \in BOOLEAN
    /\ idem \in [Keys -> {"NONE", "IN_PROGRESS"} \cup Settled]
    /\ claimedInPolicy \in [Keys -> BOOLEAN]
    /\ commandScope \in [Keys -> SUBSET Targets]
    /\ claims \in [Keys -> Nat]
    /\ executions \in [Keys -> Nat]
    /\ rolledBack \subseteq Targets
    /\ claimedClass \in [RollbackKeys -> [Targets -> Classes]]
    /\ storedRollbacks \subseteq Targets
    /\ link \in {"DISCONNECTED", "CONNECTING", "CONNECTED"}
    /\ audit \in [Keys -> {"NONE", "PENDING", "SYNCED"}]
    /\ pr \in PullRequestStates
    /\ landedFrozen \in BOOLEAN

IdempotencyEdgeTaken(e) == \E k \in Keys : <<idem[k], idem'[k]>> = e

LinkEdgeTaken(e) == <<link, link'>> = e

PhaseEdgeTaken(e) == <<phase, phase'>> = e

Init ==
    /\ verdict = 0 /\ prevVerdict = 0 /\ verdictCause = "none"
    /\ phase = "IDLE"
    /\ safety \in [Targets -> Safeties]
    /\ class = [t \in Targets |-> "NONPROD"]
    /\ plan = [t \in Targets |-> "NONE"]
    /\ attestations = {}
    /\ inventory = [t \in Targets |-> "NONPROD"]
    /\ allowSingle \in BOOLEAN
    /\ idem = [k \in Keys |-> "NONE"]
    /\ claimedInPolicy = [k \in Keys |-> FALSE]
    /\ commandScope = [k \in Keys |-> {}]
    /\ claims = [k \in Keys |-> 0]
    /\ executions = [k \in Keys |-> 0]
    /\ rolledBack = {}
    /\ claimedClass = [k \in RollbackKeys |-> NoLabels]
    /\ storedRollbacks = {}
    /\ link = "DISCONNECTED"
    /\ audit = [k \in Keys |-> "NONE"]
    /\ pr = "OPEN"
    /\ landedFrozen = FALSE

AutomatedVerdict(v) ==
    /\ phase = "IDLE"
    /\ verdict' = Max(verdict, v)
    /\ prevVerdict' = verdict
    /\ verdictCause' = "auto"
    /\ UNCHANGED <<killVars, busVars, link, audit, campaignVars>>

SignedOverride(v) ==
    /\ phase = "IDLE"
    /\ v < verdict
    /\ verdict' = v
    /\ prevVerdict' = verdict
    /\ verdictCause' = "override"
    /\ UNCHANGED <<killVars, busVars, link, audit, campaignVars>>

MovePhase(next) ==
    /\ <<phase, next>> \in PhaseEdges
    /\ phase' = next

Advance(next) ==
    /\ MovePhase(next)
    /\ UNCHANGED <<verdictVars, safety, class, plan, attestations, inventory, allowSingle, busVars, link, audit, campaignVars>>

Trigger == phase = "IDLE" /\ verdict = Confirmed /\ Advance("FREEZING")
Freeze == phase = "FREEZING" /\ Advance("RESOLVING_BLAST_RADIUS")

ResolveBlastRadius == phase = "RESOLVING_BLAST_RADIUS" /\ Advance("INSPECTING_ROLLBACK_SAFETY")

ChoosePlan ==
    /\ phase = "INSPECTING_ROLLBACK_SAFETY"
    /\ plan' \in [Targets -> {"ROLLBACK", "CONTAIN"}]
    /\ class' \in ClassProfiles(plan')
    /\ inventory' \in {i \in [Targets -> Classes \cup {"UNKNOWN"}] : \A t \in Targets : i[t] \in {class'[t], "UNKNOWN"}}
    /\ MovePhase("CONTAINING")
    /\ UNCHANGED <<verdictVars, safety, attestations, allowSingle, busVars, link, audit, campaignVars>>

FinishContainment ==
    /\ phase = "CONTAINING"
    /\ ContainPlan = {} \/ idem["contain"] \in Settled
    /\ IF RollbackPlan = {} THEN Advance("REPORTING_SECRET_EXPOSURE")
       ELSE IF WorkflowRequiresDualControl THEN Advance("AWAITING_DUAL_CONTROL")
       ELSE Advance("ROLLING_BACK")

GrantDualControl == phase = "AWAITING_DUAL_CONTROL" /\ PolicyDualControlSatisfied(RollbackPlan) /\ Advance("ROLLING_BACK")
FinishRollback == phase = "ROLLING_BACK" /\ \E key \in RollbackKeys : idem[key] \in Settled /\ Advance("REPORTING_SECRET_EXPOSURE")
Report == phase = "REPORTING_SECRET_EXPOSURE" /\ Advance("DONE")

Attest(attestation) ==
    /\ phase \in ApprovalPhases
    /\ attestations' = attestations \cup {attestation}
    /\ UNCHANGED <<verdictVars, phase, safety, class, plan, inventory, allowSingle, busVars, link, audit, campaignVars>>

ArrivalOrder(key) == key = "rollback2" => idem["rollback1"] \in Settled

Deliver(key, compliant, scope, labels) ==
    /\ phase \in CommandPhases /\ link = "CONNECTED"
    /\ idem[key] = "NONE" /\ ArrivalOrder(key)
    /\ PolicyAllows(key, compliant, scope, labels)
    /\ idem' = [idem EXCEPT ![key] = "IN_PROGRESS"]
    /\ claimedInPolicy' = [claimedInPolicy EXCEPT ![key] = PolicyAllows(key, compliant, scope, labels)]
    /\ commandScope' = [commandScope EXCEPT ![key] = scope]
    /\ claims' = [claims EXCEPT ![key] = @ + 1]
    /\ claimedClass' = IF key \in RollbackKeys THEN [claimedClass EXCEPT ![key] = labels] ELSE claimedClass
    /\ storedRollbacks' = IF key \in RollbackKeys THEN storedRollbacks \cup scope ELSE storedRollbacks
    /\ UNCHANGED <<verdictVars, killVars, executions, rolledBack, link, audit, campaignVars>>

RolledBackBy(key) ==
    IF key \in RollbackKeys THEN {t \in commandScope[key] : safety[t] = "SAFE_STATELESS"} ELSE {}

Execute(key) ==
    /\ idem[key] = "IN_PROGRESS" /\ executions[key] < claims[key]
    /\ executions' = [executions EXCEPT ![key] = @ + 1]
    /\ rolledBack' = rolledBack \cup RolledBackBy(key)
    /\ audit' = [audit EXCEPT ![key] = "PENDING"]
    /\ UNCHANGED <<verdictVars, killVars, idem, claimedInPolicy, commandScope, claims, claimedClass, storedRollbacks, link, campaignVars>>

Complete(key, outcome) ==
    /\ executions[key] > 0
    /\ <<idem[key], outcome>> \in IdempotencyEdges
    /\ outcome # "INTERRUPTED"
    /\ idem' = [idem EXCEPT ![key] = outcome]
    /\ UNCHANGED <<verdictVars, killVars, claimedInPolicy, commandScope, claims, executions, rolledBack, claimedClass, storedRollbacks, link, audit, campaignVars>>

RecoverInterrupted ==
    /\ \E key \in Keys : idem[key] = "IN_PROGRESS"
    /\ idem' = [k \in Keys |-> IF idem[k] = "IN_PROGRESS" THEN "INTERRUPTED" ELSE idem[k]]
    /\ UNCHANGED <<verdictVars, killVars, claimedInPolicy, commandScope, claims, executions, rolledBack, claimedClass, storedRollbacks, link, audit, campaignVars>>

MoveLink(next) ==
    /\ <<link, next>> \in LinkEdges
    /\ link' = next
    /\ UNCHANGED <<verdictVars, killVars, busVars, audit, campaignVars>>

BeginConnect == MoveLink("CONNECTING")
CompleteConnect == MoveLink("CONNECTED")
HandshakeFails == link = "CONNECTING" /\ MoveLink("DISCONNECTED")
Disconnect == link = "CONNECTED" /\ MoveLink("DISCONNECTED")

Flush ==
    /\ link = "CONNECTED"
    /\ \E key \in Keys :
        /\ audit[key] = "PENDING"
        /\ audit' = [audit EXCEPT ![key] = "SYNCED"]
    /\ UNCHANGED <<verdictVars, killVars, busVars, link, campaignVars>>

EdgeAdmitsLanding == ~EdgeHoldsFreeze

CampaignStep(from, to) ==
    /\ link = "CONNECTED" /\ pr = from
    /\ EdgeAdmitsLanding
    /\ pr' = to
    /\ landedFrozen' = (landedFrozen \/ EdgeHoldsFreeze)
    /\ UNCHANGED <<verdictVars, killVars, busVars, link, audit>>

MergeCampaignPR == CampaignStep("OPEN", "MERGED")
DeployCampaignMerge == CampaignStep("MERGED", "DEPLOYED")

VerdictHistoryStillRead == IF phase = "IDLE" THEN <<prevVerdict, verdictCause>> ELSE <<>>
PullRequestStillLandable == IF EdgeAdmitsLanding THEN pr ELSE "LANDING_CLOSED"
KeyStillRead(k) ==
    [idem |-> IF idem[k] \in Settled THEN "SETTLED" ELSE idem[k],
     scope |-> IF idem[k] = "IN_PROGRESS" /\ executions[k] < claims[k] THEN commandScope[k] ELSE {},
     policy |-> claimedInPolicy[k], claims |-> claims[k], executions |-> executions[k], audit |-> audit[k]]
InventoryStillRead == [t \in Targets |-> InventoryClass(t)]
StoredClassesStillRead == [t \in storedRollbacks |-> StoredClass(t)]
ApproversStillRead == [S \in SUBSET Targets |-> {a.op : a \in {x \in attestations : x.valid /\ S \subseteq x.scope}}]
FingerprintOnlyStateStillRead ==
    <<verdict, VerdictHistoryStillRead, phase, safety, class, plan, ApproversStillRead, InventoryStillRead, allowSingle,
      [k \in Keys |-> KeyStillRead(k)], rolledBack, StoredClassesStillRead, link, PullRequestStillLandable, landedFrozen>>

Next ==
    \/ \E v \in Severities : AutomatedVerdict(v) \/ SignedOverride(v)
    \/ Trigger \/ Freeze \/ ResolveBlastRadius \/ ChoosePlan
    \/ FinishContainment \/ GrantDualControl \/ FinishRollback \/ Report
    \/ \E attestation \in Attestations : Attest(attestation)
    \/ \E key \in Keys, compliant \in BOOLEAN : \E scope \in ScopesFor(key), labels \in LabelsFor(key) : Deliver(key, compliant, scope, labels)
    \/ \E key \in Keys : Execute(key)
    \/ \E key \in Keys, outcome \in {"SUCCEEDED", "FAILED"} : Complete(key, outcome)
    \/ RecoverInterrupted
    \/ BeginConnect \/ CompleteConnect \/ HandshakeFails \/ Disconnect \/ Flush
    \/ MergeCampaignPR \/ DeployCampaignMerge

Spec ==
    /\ Init
    /\ [][Next]_vars
    /\ SF_vars(BeginConnect)
    /\ SF_vars(CompleteConnect)
    /\ SF_vars(Flush)

NoOutOfPolicyMutation == \A key \in Keys : executions[key] > 0 => claimedInPolicy[key]

NoDuplicateIdempotentExecution == \A key \in Keys : executions[key] <= 1

DistinctValidApprovers(S) == {a.op : a \in {x \in attestations : x.valid /\ S \subseteq x.scope}}

ADR0020BroadRollback(scope) ==
    \/ Cardinality({t \in scope : class[t] # "NONPROD"}) > 1
    \/ \E t \in scope : class[t] = "TIER0"

ProductionRolledBack == {t \in rolledBack : class[t] # "NONPROD"}

BroadRollbackRequiresTwoDistinctValidApprovals ==
    RequireDualControlForBroadRollback /\ ADR0020BroadRollback(rolledBack)
        => Cardinality(DistinctValidApprovers(ProductionRolledBack)) >= 2

ProductionRollbackRequiresTwoDistinctValidApprovals ==
    RequireDualControlForBroadRollback /\ ~allowSingle /\ ProductionRolledBack # {}
        => Cardinality(DistinctValidApprovers(ProductionRolledBack)) >= 2

NoMergeOfFrozenCoordinate == ~landedFrozen

NoBlindRollbackOnStatefulMigration == \A t \in rolledBack : safety[t] = "SAFE_STATELESS"

ConfirmedMaliciousNeverAutoDowngraded ==
    prevVerdict = Confirmed /\ verdict < Confirmed => verdictCause = "override"

OfflineAuditEventuallyFlushed == \A key \in Keys : audit[key] = "PENDING" ~> audit[key] = "SYNCED"
=====================================================================================
