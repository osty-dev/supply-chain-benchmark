----------------------------- MODULE OIDCKeyringRotation -----------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS Replicas, Keys, BootstrapKey, MinPendingPublication, MinStandbyPublication, MinRetiringPublication,
          MaxTime, MaxRevocations, MaxHandoffs, MaxRestarts

ASSUME /\ BootstrapKey \in Keys /\ MinRetiringPublication >= 2
       /\ 1 <= MinStandbyPublication /\ MinStandbyPublication < MinPendingPublication

KeyStates == {"PENDING", "ACTIVE", "RETIRING", "RETIRED", "REVOKED"}
KeyEdges == {
    <<"PENDING", "ACTIVE">>, <<"PENDING", "REVOKED">>,
    <<"ACTIVE", "RETIRING">>, <<"ACTIVE", "REVOKED">>,
    <<"RETIRING", "RETIRED">>, <<"RETIRING", "REVOKED">>,
    <<"RETIRED", "REVOKED">>
}
Servable == {"PENDING", "ACTIVE", "RETIRING"}
ActivationPaths == {"none", "bootstrap", "scheduled", "emergency"}
Times == 0..MaxTime
Records == [st : KeyStates, ps : Times, ra : Times]

VARIABLES now, leader, handoffs, revocations, restarts, fresh, db, dbPubAt, intents, activatedBy, journal,
          view, pubAt, unpersisted, firstObserved, retiringSince, badSigns, earlyRetired, dbRevoked, seenRevoked

replicaVars == <<view, pubAt, unpersisted, fresh>>
storeVars == <<db, dbPubAt, intents, activatedBy>>
historyVars == <<firstObserved, retiringSince, badSigns, earlyRetired, dbRevoked, seenRevoked>>
boundVars == <<handoffs, revocations, restarts>>
vars == <<now, leader, boundVars, replicaVars, storeVars, journal, historyVars>>

Rec(st, ps, ra) == [st |-> st, ps |-> ps, ra |-> ra]

InitialKeyring == [k \in Keys |-> IF k = BootstrapKey THEN Rec("ACTIVE", 1, 0) ELSE Rec("PENDING", 0, 0)]

TypeOK ==
    /\ now \in 1..MaxTime /\ leader \in Replicas /\ fresh \in [Replicas -> BOOLEAN]
    /\ handoffs \in 0..MaxHandoffs /\ revocations \in 0..MaxRevocations /\ restarts \in 0..MaxRestarts
    /\ db \in [Keys -> Records] /\ dbPubAt \in Times
    /\ intents \subseteq Keys /\ activatedBy \in [Keys -> ActivationPaths]
    /\ journal \in [Replicas -> SUBSET Keys]
    /\ view \in [Replicas -> [Keys -> Records]] /\ pubAt \in [Replicas -> Times]
    /\ unpersisted \in [Replicas -> SUBSET Keys]
    /\ firstObserved \in [Keys -> Times] /\ retiringSince \in [Keys -> Times]
    /\ badSigns \subseteq (Replicas \X Keys) /\ earlyRetired \subseteq Keys
    /\ dbRevoked \subseteq Keys /\ seenRevoked \in [Replicas -> SUBSET Keys]

KeyEdgeTaken(e) == \E k \in Keys : <<db[k].st, db'[k].st>> = e

Init ==
    /\ now = 1 /\ leader \in Replicas /\ fresh = [r \in Replicas |-> TRUE]
    /\ handoffs = 0 /\ revocations = 0 /\ restarts = 0
    /\ db = InitialKeyring /\ dbPubAt = 1
    /\ intents = {} /\ activatedBy = [k \in Keys |-> IF k = BootstrapKey THEN "bootstrap" ELSE "none"]
    /\ journal = [r \in Replicas |-> {}]
    /\ view = [r \in Replicas |-> InitialKeyring] /\ pubAt = [r \in Replicas |-> 1]
    /\ unpersisted = [r \in Replicas |-> {}]
    /\ firstObserved = [k \in Keys |-> IF k = BootstrapKey THEN 1 ELSE 0]
    /\ retiringSince = [k \in Keys |-> 0]
    /\ badSigns = {} /\ earlyRetired = {} /\ dbRevoked = {}
    /\ seenRevoked = [r \in Replicas |-> {}]

ActiveIn(keyring) == {k \in Keys : keyring[k].st = "ACTIVE"}
PublishedIn(keyring) == {k \in Keys : keyring[k].ps # 0 /\ keyring[k].st \in Servable}

RecordHistory ==
    /\ dbRevoked' = dbRevoked \cup {k \in Keys : db'[k].st = "REVOKED"}
    /\ seenRevoked' = [r \in Replicas |-> seenRevoked[r] \cup {k \in Keys : view'[r][k].st = "REVOKED"}]
    /\ retiringSince' = [k \in Keys |-> IF db'[k].st = "RETIRING" /\ db[k].st # "RETIRING" THEN now ELSE retiringSince[k]]
    /\ earlyRetired' = earlyRetired \cup
           {k \in Keys : db[k].st = "RETIRING" /\ db'[k].st = "RETIRED" /\ now < retiringSince[k] + MinRetiringPublication}

ScheduledPublicationAged(publishedAt, since) == publishedAt >= since + MinPendingPublication

EmergencyPublicationAged(publishedAt, since) == publishedAt >= since + MinStandbyPublication

PublicationAged(path, publishedAt, since) ==
    IF path = "emergency" THEN EmergencyPublicationAged(publishedAt, since) ELSE ScheduledPublicationAged(publishedAt, since)

ExpectationsHold(r, changed) == \A k \in changed : db[k] = view[r][k]

Changed(r, next) == {k \in Keys : next[k] # view[r][k]}

Stored(changed, next) == [k \in Keys |-> IF k \in changed THEN next[k] ELSE db[k]]

Activated(changed, next) == {k \in changed : db[k].st = "PENDING" /\ next[k].st = "ACTIVE"}

StoreGuardsAdmit(changed, next, path, recorded) ==
    /\ \A k \in changed : db[k].st = next[k].st \/ <<db[k].st, next[k].st>> \in KeyEdges
    /\ Cardinality({k \in Keys : (IF k \in changed THEN next[k] ELSE db[k]).st = "ACTIVE"}) <= 1
    /\ \A k \in changed \cap recorded : ~(next[k].st \in Servable /\ next[k].ps # 0)
    /\ \A k \in Activated(changed, next) : next[k].ps # 0 /\ PublicationAged(path, dbPubAt, next[k].ps)
    /\ path = "emergency" /\ Activated(changed, next) # {} =>
           \E j \in recorded : j \notin Activated(changed, next) /\ Stored(changed, next)[j].st = "REVOKED"

Admitted(r, next, path, recorded) ==
    ExpectationsHold(r, Changed(r, next)) /\ StoreGuardsAdmit(Changed(r, next), next, path, recorded)

Commit(r, next, path, recorded) ==
    LET changed == Changed(r, next) IN
    IF Admitted(r, next, path, recorded)
    THEN /\ view' = [view EXCEPT ![r] = next]
         /\ db' = Stored(changed, next)
         /\ activatedBy' = [k \in Keys |-> IF k \in Activated(changed, next) THEN path ELSE activatedBy[k]]
    ELSE UNCHANGED <<view, db, activatedBy>>

Tick ==
    /\ now < MaxTime /\ \A r \in Replicas : fresh[r]
    /\ now' = now + 1
    /\ fresh' = [r \in Replicas |-> FALSE]
    /\ UNCHANGED <<boundVars, leader, view, pubAt, unpersisted, storeVars, journal, firstObserved, badSigns>>
    /\ RecordHistory

MoveLeadership(r) ==
    /\ leader # r /\ handoffs < MaxHandoffs
    /\ leader' = r
    /\ handoffs' = handoffs + 1
    /\ UNCHANGED <<now, revocations, restarts, replicaVars, storeVars, journal, firstObserved, badSigns>>
    /\ RecordHistory

OverlayWith(withdrawn) ==
    [k \in Keys |-> IF k \in withdrawn /\ db[k].st # "REVOKED" THEN Rec("REVOKED", 0, db[k].ra) ELSE db[k]]

Overlay(r) == OverlayWith(unpersisted[r] \cup intents \cup journal[r])

Sync(r) ==
    /\ view' = [view EXCEPT ![r] = Overlay(r)]
    /\ pubAt' = [pubAt EXCEPT ![r] = dbPubAt]
    /\ unpersisted' = [unpersisted EXCEPT ![r] = {k \in unpersisted[r] : db[k].st # "REVOKED"}]
    /\ journal' = [journal EXCEPT ![r] = {k \in journal[r] : ~(db[k].st = "REVOKED" /\ k \in intents)}]
    /\ fresh' = [fresh EXCEPT ![r] = TRUE]
    /\ UNCHANGED <<boundVars, now, leader, storeVars, firstObserved, badSigns>>
    /\ RecordHistory

ReplicaRestarts(r) ==
    /\ restarts < MaxRestarts
    /\ restarts' = restarts + 1
    /\ view' = [view EXCEPT ![r] = OverlayWith(intents \cup journal[r])]
    /\ pubAt' = [pubAt EXCEPT ![r] = dbPubAt]
    /\ unpersisted' = [unpersisted EXCEPT ![r] = {}]
    /\ fresh' = [fresh EXCEPT ![r] = TRUE]
    /\ UNCHANGED <<handoffs, revocations, now, leader, storeVars, journal, firstObserved, badSigns>>
    /\ RecordHistory

FlushJournal(r) ==
    /\ ~(journal[r] \subseteq intents)
    /\ intents' = intents \cup journal[r]
    /\ UNCHANGED <<boundVars, now, leader, replicaVars, db, dbPubAt, activatedBy, journal, firstObserved, badSigns>>
    /\ RecordHistory

Observed(src) == {k \in Keys : view[src][k].st \in Servable}

Republished(r, observed) ==
    [k \in Keys |->
        IF k \in observed /\ view[r][k].st \in Servable
        THEN [view[r][k] EXCEPT !.ps = IF @ = 0 THEN now ELSE @]
        ELSE [view[r][k] EXCEPT !.ps = 0]]

PublicationListsNoIntent(next) == \A k \in intents : ~(next[k].st \in Servable /\ next[k].ps # 0)

PublicationProbe(r, src) ==
    /\ r = leader
    /\ firstObserved' = [k \in Keys |-> IF k \in Observed(src) /\ firstObserved[k] = 0 THEN now ELSE firstObserved[k]]
    /\ LET next == Republished(r, Observed(src)) IN
       IF dbPubAt = pubAt[r] /\ Admitted(r, next, "none", intents) /\ PublicationListsNoIntent(next)
       THEN /\ Commit(r, next, "none", intents)
            /\ pubAt' = [pubAt EXCEPT ![r] = now]
            /\ dbPubAt' = now
       ELSE UNCHANGED <<view, db, activatedBy, pubAt, dbPubAt>>
    /\ UNCHANGED <<boundVars, now, leader, unpersisted, fresh, intents, journal, badSigns>>
    /\ RecordHistory

PublicationAgeAllowsPromotion(r, k) == ScheduledPublicationAged(pubAt[r], view[r][k].ps)

StandbyAgeAllowsPromotion(r, k) == EmergencyPublicationAged(pubAt[r], view[r][k].ps)

Promoted(r, k) ==
    [j \in Keys |->
        CASE j = k -> [view[r][j] EXCEPT !.st = "ACTIVE"]
          [] view[r][j].st = "ACTIVE" -> [view[r][j] EXCEPT !.st = "RETIRING", !.ra = now]
          [] OTHER -> view[r][j]]

Promote(r, k) ==
    /\ r = leader
    /\ view[r][k].st = "PENDING" /\ view[r][k].ps # 0
    /\ PublicationAgeAllowsPromotion(r, k)
    /\ Commit(r, Promoted(r, k), "scheduled", intents)
    /\ UNCHANGED <<boundVars, now, leader, pubAt, unpersisted, fresh, dbPubAt, intents, journal, firstObserved, badSigns>>
    /\ RecordHistory

EmergencyPromote(r, k) ==
    /\ r = leader
    /\ ActiveIn(view[r]) = {} /\ intents # {}
    /\ view[r][k].st = "PENDING" /\ view[r][k].ps # 0
    /\ StandbyAgeAllowsPromotion(r, k)
    /\ Commit(r, [view[r] EXCEPT ![k] = [@ EXCEPT !.st = "ACTIVE"]], "emergency", intents)
    /\ UNCHANGED <<boundVars, now, leader, pubAt, unpersisted, fresh, dbPubAt, intents, journal, firstObserved, badSigns>>
    /\ RecordHistory

RetiringWindowElapsed(r, k) == now >= view[r][k].ra + MinRetiringPublication

Retire(r, k) ==
    /\ r = leader
    /\ view[r][k].st = "RETIRING"
    /\ RetiringWindowElapsed(r, k)
    /\ Commit(r, [view[r] EXCEPT ![k] = [@ EXCEPT !.st = "RETIRED", !.ps = 0]], "none", intents)
    /\ UNCHANGED <<boundVars, now, leader, pubAt, unpersisted, fresh, dbPubAt, intents, journal, firstObserved, badSigns>>
    /\ RecordHistory

StandbyEligible(r, k, s) ==
    \/ s = "none"
    \/ /\ s \in Keys \ {k} /\ view[r][k].st = "ACTIVE"
       /\ view[r][s].st = "PENDING" /\ view[r][s].ps # 0
       /\ StandbyAgeAllowsPromotion(r, s)

Revoke(r, k, s, stored) ==
    /\ view[r][k].st # "REVOKED" /\ revocations < MaxRevocations
    /\ StandbyEligible(r, k, s)
    /\ revocations' = revocations + 1
    /\ journal' = [journal EXCEPT ![r] = @ \cup {k}]
    /\ \E recorded \in {intents, intents \cup {k}} :
        /\ intents' = recorded
        /\ LET revoked == [view[r] EXCEPT ![k] = [@ EXCEPT !.st = "REVOKED", !.ps = 0]]
               next == IF s = "none" THEN revoked ELSE [revoked EXCEPT ![s] = [@ EXCEPT !.st = "ACTIVE"]] IN
           IF stored /\ Admitted(r, next, "emergency", recorded)
           THEN /\ Commit(r, next, "emergency", recorded)
                /\ UNCHANGED unpersisted
           ELSE /\ view' = [view EXCEPT ![r] = revoked]
                /\ unpersisted' = [unpersisted EXCEPT ![r] = @ \cup {k}]
                /\ UNCHANGED <<db, activatedBy>>
    /\ UNCHANGED <<handoffs, restarts, now, leader, pubAt, fresh, dbPubAt, firstObserved, badSigns>>
    /\ RecordHistory

PersistRevocation(r, k) ==
    /\ r = leader
    /\ k \in unpersisted[r] \cup intents /\ db[k].st # "REVOKED"
    /\ db' = [db EXCEPT ![k] = Rec("REVOKED", 0, @.ra)]
    /\ unpersisted' = [unpersisted EXCEPT ![r] = @ \ {k}]
    /\ UNCHANGED <<boundVars, now, leader, view, pubAt, fresh, dbPubAt, intents, activatedBy, journal, firstObserved, badSigns>>
    /\ RecordHistory

VerifiersTrustScheduled(k) ==
    k = BootstrapKey \/ (firstObserved[k] # 0 /\ now >= firstObserved[k] + MinPendingPublication)

VerifiersTrustEmergency(k) ==
    firstObserved[k] # 0 /\ now >= firstObserved[k] + MinStandbyPublication

VerifiersTrust(k) ==
    IF activatedBy[k] = "emergency" THEN VerifiersTrustEmergency(k) ELSE VerifiersTrustScheduled(k)

Sign(r) ==
    /\ \E k \in ActiveIn(view[r]) :
        /\ Cardinality(ActiveIn(view[r])) = 1
        /\ k \in PublishedIn(view[r])
        /\ badSigns' = IF VerifiersTrust(k) /\ db[k].st \in {"ACTIVE", "RETIRING", "REVOKED"} /\ k \notin seenRevoked[r]
                       THEN badSigns ELSE badSigns \cup {<<r, k>>}
    /\ UNCHANGED <<boundVars, now, leader, replicaVars, storeVars, journal, firstObserved>>
    /\ RecordHistory

Next ==
    \/ Tick
    \/ \E r \in Replicas : MoveLeadership(r) \/ Sync(r) \/ Sign(r) \/ ReplicaRestarts(r) \/ FlushJournal(r)
    \/ \E r, src \in Replicas : PublicationProbe(r, src)
    \/ \E r \in Replicas, k \in Keys : Promote(r, k) \/ EmergencyPromote(r, k) \/ Retire(r, k) \/ PersistRevocation(r, k)
    \/ \E r \in Replicas, k \in Keys, s \in Keys \cup {"none"}, stored \in BOOLEAN : Revoke(r, k, s, stored)

Spec == Init /\ [][Next]_vars

AtMostOneActive ==
    /\ Cardinality(ActiveIn(db)) <= 1
    /\ \A r \in Replicas : Cardinality(ActiveIn(view[r])) <= 1

SignsOnlyWithPublishedActive == badSigns = {}

RevokedKeyNeverSignsOrRepublishes ==
    /\ \A k \in dbRevoked : db[k].st = "REVOKED"
    /\ \A r \in Replicas : \A k \in seenRevoked[r] : view[r][k].st = "REVOKED"

RetiringKeyPublishedForMinimumWindow == earlyRetired = {}
=====================================================================================
