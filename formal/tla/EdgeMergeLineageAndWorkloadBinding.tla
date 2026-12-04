------------------------ MODULE EdgeMergeLineageAndWorkloadBinding ------------------------
EXTENDS FiniteSets

CONSTANTS EdgeBranches, ForeignBranches

Branches == EdgeBranches \cup ForeignBranches
Lineages == {"DETERMINISTIC", "AGENTIC"}
Join(a, b) == IF a = "DETERMINISTIC" /\ b = "DETERMINISTIC" THEN "DETERMINISTIC" ELSE "AGENTIC"

Repos == {"payments", "sandbox"}
Workloads == {"payments-api", "sandbox-api"}
Tiers == {"TIER_0", "TIER_2"}
AutonomousTiers == {"TIER_2"}
Owner == [w \in Workloads |-> IF w = "payments-api" THEN "payments" ELSE "sandbox"]
RepoTier == [r \in Repos |-> IF r = "payments" THEN "TIER_0" ELSE "TIER_2"]
BoundTier(w) == RepoTier[Owner[w]]

VARIABLES exists, owned, lineage, tainted, moved, opened, prLineage, foreignPRs, merged, deployed, evaluated

branchVars == <<exists, owned, lineage, tainted, moved>>
prVars == <<opened, prLineage, foreignPRs, merged>>
workloadVars == <<deployed, evaluated>>
vars == <<branchVars, prVars, workloadVars>>

TypeOK ==
    /\ exists \in [Branches -> BOOLEAN]
    /\ owned \subseteq EdgeBranches
    /\ lineage \in [EdgeBranches -> Lineages]
    /\ tainted \in [Branches -> BOOLEAN]
    /\ moved \subseteq EdgeBranches
    /\ opened \subseteq EdgeBranches
    /\ prLineage \in [EdgeBranches -> Lineages]
    /\ foreignPRs \subseteq Branches
    /\ merged \subseteq Branches
    /\ deployed \subseteq (Workloads \X Tiers)
    /\ evaluated \subseteq (Workloads \X Tiers)

Init ==
    /\ exists = [b \in Branches |-> b \in ForeignBranches]
    /\ owned = {}
    /\ lineage = [b \in EdgeBranches |-> "AGENTIC"]
    /\ tainted = [b \in Branches |-> b \in ForeignBranches]
    /\ moved = {}
    /\ opened = {}
    /\ prLineage = [b \in EdgeBranches |-> "AGENTIC"]
    /\ foreignPRs = {}
    /\ merged = {}
    /\ deployed = {}
    /\ evaluated = {}

Claim(b, class, llm) ==
    /\ ~exists[b]
    /\ exists' = [exists EXCEPT ![b] = TRUE]
    /\ owned' = owned \cup {b}
    /\ lineage' = [lineage EXCEPT ![b] = class]
    /\ tainted' = [tainted EXCEPT ![b] = llm]
    /\ UNCHANGED <<moved, prVars, workloadVars>>

RunMigration(b) == Claim(b, "AGENTIC", TRUE)

PinsFromDefaultBranch(b) == Claim(b, "DETERMINISTIC", FALSE)

PinsOnEdgeBase(b, base) ==
    /\ base \in owned
    /\ base # b
    /\ base \notin moved
    /\ Claim(b, Join(lineage[base], "DETERMINISTIC"), tainted[base])

ForeignPush(b) ==
    /\ b \in owned
    /\ b \notin merged
    /\ b \notin moved
    /\ moved' = moved \cup {b}
    /\ tainted' = [tainted EXCEPT ![b] = TRUE]
    /\ UNCHANGED <<exists, owned, lineage, prVars, workloadVars>>

OpenPR(b) ==
    /\ b \in owned
    /\ b \notin opened
    /\ opened' = opened \cup {b}
    /\ prLineage' = [prLineage EXCEPT ![b] = Join(lineage[b], "DETERMINISTIC")]
    /\ UNCHANGED <<branchVars, foreignPRs, merged, workloadVars>>

ForeignOpenPR(b) ==
    /\ exists[b]
    /\ b \notin opened
    /\ b \notin foreignPRs
    /\ foreignPRs' = foreignPRs \cup {b}
    /\ UNCHANGED <<branchVars, opened, prLineage, merged, workloadVars>>

MergePR(b) ==
    /\ b \in opened
    /\ b \notin merged
    /\ b \notin moved
    /\ Join(prLineage[b], lineage[b]) = "DETERMINISTIC"
    /\ merged' = merged \cup {b}
    /\ UNCHANGED <<branchVars, opened, prLineage, foreignPRs, workloadVars>>

Redeploy(w, r) ==
    /\ Owner[w] = r
    /\ BoundTier(w) \in AutonomousTiers
    /\ deployed' = deployed \cup {<<w, BoundTier(w)>>}
    /\ UNCHANGED <<branchVars, prVars, evaluated>>

EvaluateCanary(w, r) ==
    /\ Owner[w] = r
    /\ evaluated' = evaluated \cup {<<w, BoundTier(w)>>}
    /\ UNCHANGED <<branchVars, prVars, deployed>>

Next ==
    \/ \E b \in EdgeBranches : RunMigration(b)
    \/ \E b \in EdgeBranches : PinsFromDefaultBranch(b)
    \/ \E b, base \in EdgeBranches : PinsOnEdgeBase(b, base)
    \/ \E b \in EdgeBranches : ForeignPush(b)
    \/ \E b \in EdgeBranches : OpenPR(b)
    \/ \E b \in Branches : ForeignOpenPR(b)
    \/ \E b \in Branches : MergePR(b)
    \/ \E w \in Workloads, r \in Repos : Redeploy(w, r)
    \/ \E w \in Workloads, r \in Repos : EvaluateCanary(w, r)

Spec == Init /\ [][Next]_vars

MergedImpliesDeterministicLineage == \A b \in merged : ~tainted[b]

DeployedWorkloadTierEqualsEvaluatedTier == \A pair \in deployed \cup evaluated : pair[2] = BoundTier(pair[1])

=============================================================================
