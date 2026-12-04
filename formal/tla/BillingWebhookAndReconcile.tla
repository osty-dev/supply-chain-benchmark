------------------------- MODULE BillingWebhookAndReconcile -------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS Subs, TeamSubs, MaxProviderSteps, MaxTime, GraceTicks

ASSUME TeamSubs \subseteq Subs /\ MaxProviderSteps \in Nat /\ MaxTime \in Nat /\ GraceTicks \in Nat

Times == 0..(MaxTime + 1)
ProviderStatuses == {"NONE", "ACTIVE", "PAST_DUE", "CANCELED"}
PlanStates == {"FREE", "TEAM_ACTIVE", "TEAM_PAST_DUE", "CANCELED"}
Entitled == {"TEAM_ACTIVE", "TEAM_PAST_DUE"}
PlanEdges == {
    <<"FREE", "TEAM_ACTIVE">>, <<"FREE", "CANCELED">>,
    <<"TEAM_ACTIVE", "TEAM_PAST_DUE">>, <<"TEAM_ACTIVE", "CANCELED">>,
    <<"TEAM_PAST_DUE", "FREE">>, <<"TEAM_PAST_DUE", "TEAM_ACTIVE">>, <<"TEAM_PAST_DUE", "CANCELED">>,
    <<"CANCELED", "TEAM_ACTIVE">>
}
ProviderEdges == {
    <<"NONE", "ACTIVE">>, <<"ACTIVE", "PAST_DUE">>, <<"PAST_DUE", "ACTIVE">>,
    <<"ACTIVE", "CANCELED">>, <<"PAST_DUE", "CANCELED">>
}
Events == Subs \X (ProviderStatuses \ {"NONE"}) \X BOOLEAN \X Times

VARIABLES now, provider, teamPrice, providerAt, steps, sent, processed,
          state, bound, pstatus, last, since, expires,
          recon, snapSub, snapStatus, snapTeam, snapAt, fetchedAt,
          basisAt, cancelAt, priceGoneAt, highWater, episodeSince, episodeExpires

providerVars == <<provider, teamPrice, providerAt, steps, sent>>
orgVars == <<state, bound, pstatus, last, since, expires>>
reconVars == <<recon, snapSub, snapStatus, snapTeam, snapAt, fetchedAt>>
historyVars == <<basisAt, cancelAt, priceGoneAt, highWater, episodeSince, episodeExpires>>
vars == <<now, providerVars, processed, orgVars, reconVars, historyVars>>

Max(a, b) == IF a >= b THEN a ELSE b

TypeOK ==
    /\ now \in 1..MaxTime
    /\ provider \in [Subs -> ProviderStatuses] /\ teamPrice \in [Subs -> BOOLEAN] /\ providerAt \in [Subs -> Times]
    /\ steps \in 0..MaxProviderSteps
    /\ sent \subseteq Events /\ processed \subseteq sent
    /\ state \in PlanStates /\ bound \in Subs \cup {"none"} /\ pstatus \in ProviderStatuses
    /\ last \in Times /\ since \in Times /\ expires \in 0..(MaxTime + 1 + GraceTicks)
    /\ recon \in {"IDLE", "FETCHED"} /\ snapSub \in Subs \cup {"none"} /\ snapStatus \in ProviderStatuses /\ snapTeam \in BOOLEAN
    /\ snapAt \in Times /\ fetchedAt \in Times
    /\ basisAt \in Times /\ cancelAt \in Times /\ priceGoneAt \in Times /\ highWater \in Times
    /\ episodeSince \in Times /\ episodeExpires \in 0..(MaxTime + 1 + GraceTicks)

PlanEdgeTaken(e) == <<state, state'>> = e

ProviderEdgeTaken(e) == \E s \in Subs : <<provider[s], provider'[s]>> = e

Init ==
    /\ now = 1
    /\ provider = [s \in Subs |-> "NONE"] /\ teamPrice = [s \in Subs |-> s \in TeamSubs] /\ providerAt = [s \in Subs |-> 0]
    /\ steps = 0 /\ sent = {} /\ processed = {}
    /\ state = "FREE" /\ bound = "none" /\ pstatus = "NONE"
    /\ last = 0 /\ since = 0 /\ expires = 0
    /\ recon = "IDLE" /\ snapSub = "none" /\ snapStatus = "NONE" /\ snapTeam = FALSE /\ snapAt = 0 /\ fetchedAt = 0
    /\ basisAt = 0 /\ cancelAt = 0 /\ priceGoneAt = 0 /\ highWater = 0 /\ episodeSince = 0 /\ episodeExpires = 0

CanTransition(from, to) == from = to \/ <<from, to>> \in PlanEdges

BoundTo(s, st) == bound = "none" \/ bound = s \/ (state = "CANCELED" /\ st = "ACTIVE")

TeamPriceRemoved(st, tp) == ~tp /\ st # "CANCELED"

TargetState(s, st, tp) ==
    CASE TeamPriceRemoved(st, tp) /\ state = "FREE" -> "FREE"
      [] TeamPriceRemoved(st, tp) -> "CANCELED"
      [] st = "ACTIVE" -> "TEAM_ACTIVE"
      [] st = "CANCELED" -> "CANCELED"
      [] st = "PAST_DUE" /\ state \in Entitled -> "TEAM_PAST_DUE"
      [] st = "PAST_DUE" /\ state = "FREE" /\ bound = s -> "FREE"
      [] OTHER -> "INVALID"

Fresh(occurred) == last = 0 \/ occurred > last

AffectsTeamPlan(s, st, tp) == ~TeamPriceRemoved(st, tp) \/ bound = s

Applies(s, st, tp, occurred) ==
    /\ BoundTo(s, st)
    /\ Fresh(occurred)
    /\ AffectsTeamPlan(s, st, tp)
    /\ TargetState(s, st, tp) # "INVALID"
    /\ CanTransition(state, TargetState(s, st, tp))

GraceSince(occurred) == IF state = "TEAM_PAST_DUE" /\ since # 0 THEN since ELSE occurred
GraceUntil(occurred) == IF state = "TEAM_PAST_DUE" /\ since # 0 THEN expires ELSE occurred + GraceTicks

RecordedProviderStatus(st, tp, target) ==
    CASE ~TeamPriceRemoved(st, tp) -> st
      [] target = "FREE" -> pstatus
      [] OTHER -> "CANCELED"

Apply(s, st, tp, occurred, providerTime) ==
    LET target == TargetState(s, st, tp) IN
    /\ state' = target
    /\ bound' = s
    /\ pstatus' = RecordedProviderStatus(st, tp, target)
    /\ last' = occurred
    /\ since' = IF target = "TEAM_PAST_DUE" THEN GraceSince(occurred) ELSE 0
    /\ expires' = IF target = "TEAM_PAST_DUE" THEN GraceUntil(occurred) ELSE 0
    /\ basisAt' = providerTime
    /\ cancelAt' = IF target = "CANCELED" THEN Max(cancelAt, providerTime) ELSE cancelAt

Decide(s, st, tp, occurred, providerTime) ==
    IF Applies(s, st, tp, occurred)
    THEN Apply(s, st, tp, occurred, providerTime)
    ELSE UNCHANGED <<orgVars, basisAt, cancelAt>>

RecordPriceGone(s, st, tp, providerTime) ==
    priceGoneAt' = IF bound = s /\ TeamPriceRemoved(st, tp) THEN Max(priceGoneAt, providerTime) ELSE priceGoneAt

RecordHistory ==
    /\ highWater' = Max(highWater, last')
    /\ episodeSince' = IF state' # "TEAM_PAST_DUE" THEN 0 ELSE IF state # "TEAM_PAST_DUE" THEN since' ELSE episodeSince
    /\ episodeExpires' = IF state' # "TEAM_PAST_DUE" THEN 0 ELSE IF state # "TEAM_PAST_DUE" THEN expires' ELSE episodeExpires

ProviderChange(s, to) ==
    /\ steps < MaxProviderSteps /\ now < MaxTime
    /\ <<provider[s], to>> \in ProviderEdges
    /\ now' = now + 1
    /\ provider' = [provider EXCEPT ![s] = to]
    /\ providerAt' = [providerAt EXCEPT ![s] = now + 1]
    /\ steps' = steps + 1
    /\ sent' = sent \cup {<<s, to, teamPrice[s], now + 1>>}
    /\ UNCHANGED <<teamPrice, processed, orgVars, reconVars, basisAt, cancelAt, priceGoneAt>>
    /\ RecordHistory

ProviderSetTeamPrice(s, has) ==
    /\ steps < MaxProviderSteps /\ now < MaxTime
    /\ s \in TeamSubs /\ provider[s] \in {"ACTIVE", "PAST_DUE"} /\ teamPrice[s] # has
    /\ now' = now + 1
    /\ teamPrice' = [teamPrice EXCEPT ![s] = has]
    /\ providerAt' = [providerAt EXCEPT ![s] = now + 1]
    /\ steps' = steps + 1
    /\ sent' = sent \cup {<<s, provider[s], has, now + 1>>}
    /\ UNCHANGED <<provider, processed, orgVars, reconVars, basisAt, cancelAt, priceGoneAt>>
    /\ RecordHistory

Tick ==
    /\ now < MaxTime
    /\ now' = now + 1
    /\ UNCHANGED <<providerVars, processed, orgVars, reconVars, basisAt, cancelAt, priceGoneAt>>
    /\ RecordHistory

DeliverWebhook(e) ==
    /\ e \in sent
    /\ IF e \in processed
       THEN UNCHANGED <<processed, orgVars, basisAt, cancelAt, priceGoneAt>>
       ELSE /\ processed' = processed \cup {e}
            /\ RecordPriceGone(e[1], e[2], e[3], e[4])
            /\ Decide(e[1], e[2], e[3], e[4], e[4])
    /\ UNCHANGED <<now, providerVars, reconVars>>
    /\ RecordHistory

FetchSnapshot ==
    /\ recon = "IDLE" /\ bound # "none"
    /\ recon' = "FETCHED"
    /\ snapSub' = bound
    /\ snapStatus' = provider[bound]
    /\ snapTeam' = teamPrice[bound]
    /\ snapAt' = providerAt[bound]
    /\ fetchedAt' = now
    /\ UNCHANGED <<now, providerVars, processed, orgVars, basisAt, cancelAt, priceGoneAt>>
    /\ RecordHistory

ReconcileOccurredAt == fetchedAt

ApplySnapshotUnderLock ==
    /\ recon = "FETCHED"
    /\ IF bound = snapSub
       THEN /\ RecordPriceGone(snapSub, snapStatus, snapTeam, snapAt)
            /\ Decide(snapSub, snapStatus, snapTeam, ReconcileOccurredAt, snapAt)
       ELSE UNCHANGED <<orgVars, basisAt, cancelAt, priceGoneAt>>
    /\ recon' = "IDLE" /\ snapSub' = "none" /\ snapStatus' = "NONE" /\ snapTeam' = FALSE /\ snapAt' = 0 /\ fetchedAt' = 0
    /\ UNCHANGED <<now, providerVars, processed>>
    /\ RecordHistory

ExpireGrace ==
    /\ state = "TEAM_PAST_DUE" /\ expires # 0 /\ now >= expires
    /\ state' = "FREE" /\ since' = 0 /\ expires' = 0
    /\ UNCHANGED <<now, providerVars, processed, bound, pstatus, last, reconVars, basisAt, cancelAt, priceGoneAt>>
    /\ RecordHistory

Next ==
    \/ \E s \in Subs, to \in ProviderStatuses : ProviderChange(s, to)
    \/ \E s \in Subs, has \in BOOLEAN : ProviderSetTeamPrice(s, has)
    \/ Tick
    \/ \E e \in Events : DeliverWebhook(e)
    \/ FetchSnapshot
    \/ ApplySnapshotUnderLock
    \/ ExpireGrace

Spec == Init /\ [][Next]_vars

LastEventTimeMonotone == last >= highWater

GraceClockFixedPerEpisode ==
    state = "TEAM_PAST_DUE" => since = episodeSince /\ expires = episodeExpires

NeverEntitledAfterProviderCancelUnlessLaterActive ==
    state \in Entitled => basisAt > cancelAt

EntitledOnlyByTheTeamPrice ==
    state \in Entitled => bound \in TeamSubs /\ basisAt > priceGoneAt
=====================================================================================
