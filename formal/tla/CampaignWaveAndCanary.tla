---------------------------- MODULE CampaignWaveAndCanary ----------------------------
EXTENDS Naturals, FiniteSets, TLC

CONSTANTS UpstreamTargets, DownstreamTargets, SoakTicks, ZeroOOMKills, TLSHandshakeGated

ASSUME ZeroOOMKills \in BOOLEAN /\ TLSHandshakeGated \in BOOLEAN

Targets == UpstreamTargets \cup DownstreamTargets
MaxWave == 2
WaveOf == [t \in Targets |-> IF t \in UpstreamTargets THEN 1 ELSE 2]

Observability == {"OK", "NO_PROVIDER", "LOW_TRAFFIC", "TLS_FAILING"}
Statuses == {"PENDING", "SPECULATIVE_CI", "PR_OPENED", "AUTO_MERGED", "CANARY_SOAK", "DEPLOYED", "SKIPPED", "FAILED", "HANDED_OFF"}
HandOffStatuses == {"PR_OPENED", "AUTO_MERGED"}
PreDeployStatuses == {"PENDING", "SPECULATIVE_CI", "PR_OPENED", "AUTO_MERGED"}
RolloutSources == {"PENDING", "PR_OPENED", "AUTO_MERGED"}
Applied == {"NO", "YES", "UNKNOWN"}
ExecutionEdges == {
    <<"PENDING", "SPECULATIVE_CI">>, <<"PENDING", "CANARY_SOAK">>, <<"PENDING", "DEPLOYED">>,
    <<"PENDING", "SKIPPED">>, <<"PENDING", "FAILED">>,
    <<"SPECULATIVE_CI", "PR_OPENED">>, <<"SPECULATIVE_CI", "FAILED">>,
    <<"PR_OPENED", "AUTO_MERGED">>, <<"PR_OPENED", "CANARY_SOAK">>, <<"PR_OPENED", "SKIPPED">>, <<"PR_OPENED", "FAILED">>,
    <<"PR_OPENED", "HANDED_OFF">>,
    <<"AUTO_MERGED", "CANARY_SOAK">>, <<"AUTO_MERGED", "SKIPPED">>, <<"AUTO_MERGED", "FAILED">>, <<"AUTO_MERGED", "HANDED_OFF">>,
    <<"CANARY_SOAK", "DEPLOYED">>, <<"CANARY_SOAK", "FAILED">>
}
GateStates == {"NONE", "SOAKING", "HOLD", "PROMOTED", "ROLLED_BACK"}
Resolutions == {"PROMOTE", "EXTEND_SOAK", "ROLLBACK"}
Waves == 1..MaxWave

VARIABLES status, done, upstreamUnrecorded, applied,
          gate, obs, soak, oom, promotion, holdSignal, liveSignal,
          wave, awaiting, halted, approved, haltApproved, resumed, paused, haltedAwait, closed

dispatchVars == <<upstreamUnrecorded, applied>>
targetVars == <<status, done, dispatchVars>>
canaryVars == <<gate, obs, soak, oom, promotion, holdSignal, liveSignal>>
waveVars == <<wave, awaiting, halted, approved, haltApproved, resumed, paused, haltedAwait, closed>>
releaseVars == <<approved, haltApproved, resumed, paused, haltedAwait, closed>>
vars == <<targetVars, canaryVars, waveVars>>

TypeOK ==
    /\ status \in [Targets -> Statuses]
    /\ done \in [Targets -> BOOLEAN]
    /\ upstreamUnrecorded \in BOOLEAN
    /\ applied \in [Targets -> Applied]
    /\ gate \in [Targets -> GateStates]
    /\ obs \in [Targets -> Observability]
    /\ soak \in [Targets -> 0..SoakTicks]
    /\ oom \in [Targets -> BOOLEAN]
    /\ promotion \in [Targets -> {"none", "observed", "live_operator", "stale_operator"}]
    /\ holdSignal \in [Targets -> {"none"} \cup Resolutions]
    /\ liveSignal \in [Targets -> BOOLEAN]
    /\ wave \in Waves /\ awaiting \in 0..MaxWave
    /\ approved \subseteq Waves /\ haltApproved \subseteq Waves /\ resumed \subseteq Waves
    /\ halted \in BOOLEAN /\ paused \in BOOLEAN /\ haltedAwait \in BOOLEAN /\ closed \in BOOLEAN

ExecutionEdgeTaken(e) == \E t \in Targets : <<status[t], status'[t]>> = e

Init ==
    /\ status = [t \in Targets |-> "PENDING"]
    /\ done = [t \in Targets |-> FALSE]
    /\ upstreamUnrecorded = FALSE
    /\ applied = [t \in Targets |-> "NO"]
    /\ gate = [t \in Targets |-> "NONE"]
    /\ obs \in [Targets -> Observability]
    /\ soak = [t \in Targets |-> 0]
    /\ oom = [t \in Targets |-> FALSE]
    /\ promotion = [t \in Targets |-> "none"]
    /\ holdSignal = [t \in Targets |-> "none"]
    /\ liveSignal = [t \in Targets |-> FALSE]
    /\ wave = 1 /\ awaiting = 0 /\ halted = FALSE
    /\ approved = {} /\ haltApproved = {} /\ resumed = {}
    /\ paused = FALSE /\ haltedAwait = FALSE /\ closed = FALSE

Active(t) == WaveOf[t] = wave /\ awaiting = 0 /\ ~done[t]

Mark(t, next) == status' = [status EXCEPT ![t] = next]

Settle(t) == done' = [done EXCEPT ![t] = TRUE]

StartCI(t) ==
    /\ Active(t) /\ status[t] = "PENDING"
    /\ Mark(t, "SPECULATIVE_CI")
    /\ UNCHANGED <<done, dispatchVars, canaryVars, waveVars>>

CIPasses(t) ==
    /\ Active(t) /\ status[t] = "SPECULATIVE_CI"
    /\ Mark(t, "PR_OPENED")
    /\ UNCHANGED <<done, dispatchVars, canaryVars, waveVars>>

CIFailsFromBump(t) ==
    /\ Active(t) /\ status[t] = "SPECULATIVE_CI"
    /\ Mark(t, "FAILED") /\ Settle(t)
    /\ halted' = TRUE
    /\ UNCHANGED <<dispatchVars, canaryVars, wave, awaiting, releaseVars>>

TierCapsAtPullRequest(t) ==
    /\ Active(t) /\ status[t] = "PR_OPENED"
    /\ Settle(t)
    /\ UNCHANGED <<status, dispatchVars, canaryVars, waveVars>>

AutoMerge(t) ==
    /\ Active(t) /\ status[t] = "PR_OPENED" /\ ~paused
    /\ Mark(t, "AUTO_MERGED")
    /\ UNCHANGED <<done, dispatchVars, canaryVars, waveVars>>

RolloutLeftToOwnerPipeline(t) ==
    /\ Active(t) /\ status[t] = "AUTO_MERGED"
    /\ Settle(t)
    /\ UNCHANGED <<status, dispatchVars, canaryVars, waveVars>>

RolloutRejectedBeforeDeploy(t) ==
    /\ Active(t) /\ status[t] \in RolloutSources
    /\ Mark(t, "SKIPPED") /\ Settle(t)
    /\ UNCHANGED <<dispatchVars, canaryVars, waveVars>>

TargetFailsBeforeApply(t) ==
    /\ Active(t) /\ status[t] \in RolloutSources
    /\ Mark(t, "FAILED") /\ Settle(t)
    /\ halted' = TRUE
    /\ UNCHANGED <<dispatchVars, canaryVars, wave, awaiting, releaseVars>>

RolloutWithoutWorkloads(t) ==
    /\ Active(t) /\ status[t] = "PENDING" /\ ~paused
    /\ Mark(t, "DEPLOYED") /\ Settle(t)
    /\ UNCHANGED <<dispatchVars, canaryVars, waveVars>>

HoldIfUnrecorded(recorded) == halted' = (halted \/ ~recorded)

DeployCanary(t, recorded) ==
    /\ Active(t) /\ status[t] \in RolloutSources /\ ~paused
    /\ upstreamUnrecorded' = (upstreamUnrecorded \/ (~recorded /\ WaveOf[t] < MaxWave))
    /\ applied' = [applied EXCEPT ![t] = "YES"]
    /\ HoldIfUnrecorded(recorded)
    /\ Mark(t, "CANARY_SOAK")
    /\ gate' = [gate EXCEPT ![t] = "SOAKING"]
    /\ UNCHANGED <<done, obs, soak, oom, promotion, holdSignal, liveSignal, wave, awaiting, releaseVars>>

DeployAppliedButUnavailable(t) ==
    /\ Active(t) /\ status[t] \in RolloutSources /\ ~paused
    /\ applied' = [applied EXCEPT ![t] = "YES"]
    /\ gate' = [gate EXCEPT ![t] = "ROLLED_BACK"]
    /\ Mark(t, "FAILED") /\ Settle(t)
    /\ halted' = TRUE
    /\ UNCHANGED <<upstreamUnrecorded, obs, soak, oom, promotion, holdSignal, liveSignal, wave, awaiting, releaseVars>>

DeployOutcomeUnknown(t) ==
    /\ Active(t) /\ status[t] \in RolloutSources /\ ~paused
    /\ applied' = [applied EXCEPT ![t] = "UNKNOWN"]
    /\ upstreamUnrecorded' = (upstreamUnrecorded \/ WaveOf[t] < MaxWave)
    /\ Mark(t, "FAILED") /\ Settle(t)
    /\ halted' = TRUE
    /\ UNCHANGED <<canaryVars, wave, awaiting, releaseVars>>

SoakTick(t) ==
    /\ gate[t] = "SOAKING" /\ soak[t] < SoakTicks
    /\ soak' = [soak EXCEPT ![t] = @ + 1]
    /\ UNCHANGED <<targetVars, gate, obs, oom, promotion, holdSignal, liveSignal, waveVars>>

CanaryOOMKilled(t) ==
    /\ gate[t] = "SOAKING" /\ ~oom[t]
    /\ oom' = [oom EXCEPT ![t] = TRUE]
    /\ UNCHANGED <<targetVars, gate, obs, soak, promotion, holdSignal, liveSignal, waveVars>>

SoakComplete(t, claimedFinal) == soak[t] = SoakTicks

RollBack(t) ==
    /\ gate' = [gate EXCEPT ![t] = "ROLLED_BACK"]
    /\ Mark(t, "FAILED") /\ Settle(t)
    /\ halted' = TRUE
    /\ UNCHANGED dispatchVars

ObservableOOM(t) == oom[t] /\ obs[t] # "NO_PROVIDER"

OOMGateTrips(t) == ZeroOOMKills /\ ObservableOOM(t)

TLSGateTrips(t) == TLSHandshakeGated /\ obs[t] = "TLS_FAILING"

HealthyTraffic(t) == obs[t] = "OK" \/ (obs[t] = "TLS_FAILING" /\ ~TLSHandshakeGated)

Observe(t, regression, claimedFinal) ==
    /\ gate[t] = "SOAKING"
    /\ CASE obs[t] = "NO_PROVIDER" ->
                /\ gate' = [gate EXCEPT ![t] = "HOLD"]
                /\ UNCHANGED <<targetVars, obs, soak, oom, promotion, holdSignal, liveSignal, waveVars>>
         [] OOMGateTrips(t) \/ TLSGateTrips(t) \/ (HealthyTraffic(t) /\ regression) ->
                /\ RollBack(t)
                /\ UNCHANGED <<obs, soak, oom, promotion, holdSignal, liveSignal, wave, awaiting, releaseVars>>
         [] obs[t] = "LOW_TRAFFIC" /\ ~OOMGateTrips(t) /\ SoakComplete(t, claimedFinal) ->
                /\ gate' = [gate EXCEPT ![t] = "HOLD"]
                /\ UNCHANGED <<targetVars, obs, soak, oom, promotion, holdSignal, liveSignal, waveVars>>
         [] HealthyTraffic(t) /\ ~OOMGateTrips(t) /\ ~regression /\ SoakComplete(t, claimedFinal) ->
                /\ gate' = [gate EXCEPT ![t] = "PROMOTED"]
                /\ promotion' = [promotion EXCEPT ![t] = "observed"]
                /\ UNCHANGED <<targetVars, obs, soak, oom, holdSignal, liveSignal, waveVars>>
         [] OTHER -> UNCHANGED vars

SignalHoldAccepted(t) == gate[t] = "HOLD" /\ holdSignal[t] = "none"

OperatorSignal(t, resolution) ==
    /\ IF SignalHoldAccepted(t)
       THEN /\ holdSignal' = [holdSignal EXCEPT ![t] = resolution]
            /\ liveSignal' = [liveSignal EXCEPT ![t] = gate[t] = "HOLD"]
       ELSE UNCHANGED <<holdSignal, liveSignal>>
    /\ UNCHANGED <<targetVars, gate, obs, soak, oom, promotion, waveVars>>

ResolveHold(t) ==
    /\ gate[t] = "HOLD" /\ holdSignal[t] # "none"
    /\ holdSignal' = [holdSignal EXCEPT ![t] = "none"]
    /\ liveSignal' = [liveSignal EXCEPT ![t] = FALSE]
    /\ CASE holdSignal[t] = "PROMOTE" ->
                /\ gate' = [gate EXCEPT ![t] = "PROMOTED"]
                /\ promotion' = [promotion EXCEPT ![t] = IF liveSignal[t] THEN "live_operator" ELSE "stale_operator"]
                /\ UNCHANGED <<targetVars, obs, soak, oom, waveVars>>
         [] holdSignal[t] = "ROLLBACK" ->
                /\ RollBack(t)
                /\ UNCHANGED <<obs, soak, oom, promotion, wave, awaiting, releaseVars>>
         [] OTHER ->
                /\ gate' = [gate EXCEPT ![t] = "SOAKING"]
                /\ soak' = [soak EXCEPT ![t] = 0]
                /\ UNCHANGED <<targetVars, obs, oom, promotion, waveVars>>

FinishRollout(t) ==
    /\ gate[t] = "PROMOTED" /\ status[t] = "CANARY_SOAK" /\ ~done[t] /\ ~paused
    /\ Mark(t, "DEPLOYED") /\ Settle(t)
    /\ UNCHANGED <<dispatchVars, canaryVars, waveVars>>

RolloutRejectedAfterCanary(t) ==
    /\ gate[t] = "PROMOTED" /\ status[t] = "CANARY_SOAK" /\ ~done[t]
    /\ Mark(t, "FAILED") /\ Settle(t)
    /\ halted' = TRUE
    /\ UNCHANGED <<dispatchVars, canaryVars, wave, awaiting, releaseVars>>

WaveSettled == \A t \in Targets : WaveOf[t] = wave => done[t]

AdvanceWave ==
    /\ awaiting = 0 /\ wave < MaxWave /\ WaveSettled
    /\ IF halted \/ paused
       THEN /\ awaiting' = wave + 1
            /\ haltedAwait' = halted
            /\ UNCHANGED <<wave, halted>>
       ELSE /\ wave' = wave + 1
            /\ UNCHANGED <<awaiting, halted, haltedAwait>>
    /\ UNCHANGED <<targetVars, canaryVars, approved, haltApproved, resumed, paused, closed>>

ApprovalAccepted(w) == awaiting = w /\ halted

ApproveWave(w) ==
    /\ approved' = IF ApprovalAccepted(w) THEN approved \cup {w} ELSE approved
    /\ haltApproved' = IF w \in approved' \ approved /\ halted THEN haltApproved \cup {w} ELSE haltApproved
    /\ UNCHANGED <<targetVars, canaryVars, wave, awaiting, halted, resumed, paused, haltedAwait, closed>>

Pause ==
    /\ ~paused
    /\ paused' = TRUE
    /\ UNCHANGED <<targetVars, canaryVars, wave, awaiting, halted, approved, haltApproved, resumed, haltedAwait, closed>>

Resume ==
    /\ paused
    /\ paused' = FALSE
    /\ UNCHANGED <<targetVars, canaryVars, wave, awaiting, halted, approved, haltApproved, resumed, haltedAwait, closed>>

KillSwitchHalt ==
    /\ ~halted
    /\ halted' = TRUE
    /\ UNCHANGED <<targetVars, canaryVars, wave, awaiting, releaseVars>>

ContinueWave ==
    /\ awaiting # 0 /\ ~paused
    /\ awaiting \in approved \/ ~halted
    /\ wave' = awaiting
    /\ awaiting' = 0
    /\ halted' = FALSE
    /\ haltedAwait' = FALSE
    /\ resumed' = IF halted THEN resumed \cup {awaiting} ELSE resumed
    /\ UNCHANGED <<targetVars, canaryVars, approved, haltApproved, paused, closed>>

CloseCampaign ==
    /\ ~closed /\ wave = MaxWave /\ awaiting = 0 /\ WaveSettled /\ ~paused
    /\ closed' = TRUE
    /\ status' = [t \in Targets |-> IF status[t] \in HandOffStatuses THEN "HANDED_OFF" ELSE status[t]]
    /\ UNCHANGED <<done, dispatchVars, canaryVars, wave, awaiting, halted, approved, haltApproved, resumed, paused, haltedAwait>>

Next ==
    \/ \E t \in Targets :
        \/ StartCI(t) \/ CIPasses(t) \/ CIFailsFromBump(t) \/ TierCapsAtPullRequest(t)
        \/ AutoMerge(t) \/ RolloutLeftToOwnerPipeline(t) \/ RolloutRejectedBeforeDeploy(t) \/ TargetFailsBeforeApply(t) \/ RolloutWithoutWorkloads(t)
        \/ \E recorded \in BOOLEAN : DeployCanary(t, recorded)
        \/ DeployAppliedButUnavailable(t) \/ DeployOutcomeUnknown(t)
        \/ SoakTick(t) \/ CanaryOOMKilled(t)
        \/ \E regression, claimedFinal \in BOOLEAN : Observe(t, regression, claimedFinal)
        \/ \E resolution \in Resolutions : OperatorSignal(t, resolution)
        \/ ResolveHold(t) \/ FinishRollout(t) \/ RolloutRejectedAfterCanary(t)
    \/ AdvanceWave
    \/ \E w \in Waves : ApproveWave(w)
    \/ Pause \/ Resume \/ KillSwitchHalt
    \/ ContinueWave
    \/ CloseCampaign

Spec == Init /\ [][Next]_vars

NoDownstreamBeforeUpstreamWave ==
    \A t, u \in Targets : WaveOf[u] < WaveOf[t] /\ status[t] # "PENDING" => done[u]

NoAutoPromoteWithoutObservability ==
    \A t \in Targets :
        /\ promotion[t] = "observed" => HealthyTraffic(t) /\ soak[t] = SoakTicks
        /\ promotion[t] # "stale_operator"

NoPromotionAfterOOMKill == ZeroOOMKills => \A t \in Targets : gate[t] = "PROMOTED" => ~ObservableOOM(t)

NoAutoPromoteWithoutTLSHandshakeEvidence ==
    TLSHandshakeGated => \A t \in Targets : promotion[t] = "observed" => obs[t] = "OK"

TargetTransitionsAlwaysLegal ==
    [][\A t \in Targets : status'[t] # status[t] => <<status[t], status'[t]>> \in ExecutionEdges]_vars

HaltedWaveRequiresLiveApproval == resumed \subseteq haltApproved

ResumeNeverClearsHalt == awaiting # 0 /\ haltedAwait => halted

AppliedMutationNeverRedispatched == \A t \in Targets : gate[t] # "NONE" => status[t] \notin PreDeployStatuses

UnrecordedWaveNeedsApproval == upstreamUnrecorded /\ wave = MaxWave => MaxWave \in resumed

ClosedCampaignLeavesNoOpenPullRequest == closed => \A t \in Targets : status[t] \notin HandOffStatuses

AppliedDeployNeverLeftUngated ==
    \A t \in Targets : status[t] = "FAILED" =>
        /\ applied[t] = "YES" => gate[t] \in {"ROLLED_BACK", "PROMOTED"}
        /\ applied[t] = "UNKNOWN" /\ WaveOf[t] < MaxWave => upstreamUnrecorded

RolloutSteps == {"AUTO_MERGED", "CANARY_SOAK", "DEPLOYED"}

PauseHoldsInFlightTargets ==
    [][paused => \A t \in Targets : status'[t] = status[t] \/ status'[t] \notin RolloutSteps]_vars

PausedWaveNeverAdvances == [][paused => wave' = wave]_vars

PauseClearedOnlyByResume ==
    [][paused /\ ~paused' => UNCHANGED <<targetVars, canaryVars, wave, awaiting, halted, approved, haltApproved, resumed, haltedAwait>>]_vars

TargetSymmetry == Permutations(UpstreamTargets) \cup Permutations(DownstreamTargets)
=====================================================================================
