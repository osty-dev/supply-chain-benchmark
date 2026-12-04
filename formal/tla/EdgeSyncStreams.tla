------------------------- MODULE EdgeSyncStreams -------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS MaxBatch, Colliding, MaxEntry, MaxFlush, Ecosystems, InitiallySubscribed

Batches == 1..MaxBatch
Entries == 1..MaxEntry
FlushIds == 1..MaxFlush
Skip(e, a, f) == [eco |-> e, after |-> a, floor |-> f]
Skips == [eco : Ecosystems, after : 0..MaxBatch, floor : Batches]
FlushMsg(f, s) == [kind |-> "flush", id |-> f, seqs |-> s]
AckMsg(f, s) == [kind |-> "ack", id |-> f, seqs |-> s]
Messages == [kind : {"flush", "ack"}, id : FlushIds, seqs : SUBSET Entries]
IdleEcosystem == CHOOSE e \in Ecosystems : TRUE

VARIABLES ecoOf, published, brainFloor,
          stored, blocks, skips, ledgered, subscribed,
          detLast, detAlerts, primed, streamEco, streamNext, pendingDetector, provisional,
          appended, synced, received,
          connected, inFlight, inFlightSeqs, net,
          maxCursor, sentEver, verifiedHead

brainVars == <<ecoOf, published, brainFloor>>
nsDurable == <<stored, blocks, skips, ledgered, subscribed>>
nsVolatile == <<detLast, detAlerts, primed, streamEco, streamNext, pendingDetector, provisional>>
auditDurable == <<appended, synced, received>>
auditVolatile == <<connected, inFlight, inFlightSeqs, net>>
ghostVars == <<maxCursor, sentEver, verifiedHead>>
vars == <<brainVars, nsDurable, nsVolatile, auditDurable, auditVolatile, ghostVars>>

Max(S) == IF S = {} THEN 0 ELSE CHOOSE m \in S : \A x \in S : x <= m
Min(S) == CHOOSE m \in S : \A x \in S : m <= x

Published(e) == {b \in 1..published : ecoOf[b] = e}
Stored(e) == {b \in stored : ecoOf[b] = e}

Cursor(e) == Max(Stored(e) \cup {s.floor : s \in {k \in skips : k.eco = e}})

LatestStored(e) == Max(Stored(e))

Predecessor(b) == Max({c \in Published(ecoOf[b]) : c < b})

EvictedThrough(e) == Max({b \in Published(e) : b <= brainFloor})

Ledgered(e, b) == \E s \in ledgered : s.eco = e /\ s.after < b /\ b <= s.floor

FloorClaim(e, f, signed) == [eco |-> e, floor |-> f, signed |-> signed]

BrainSignedFloors == {FloorClaim(ecoOf[b], b, TRUE) : b \in {c \in 1..published : c <= brainFloor}}

AttackerForgedFloors == {FloorClaim(e, f, FALSE) : e \in Ecosystems, f \in Batches}

OfferedFloors == BrainSignedFloors \cup AttackerForgedFloors

AcceptsFloor(claim, e) ==
    /\ claim.signed
    /\ claim.eco = e
    /\ claim.floor > Cursor(e)

ContinuesChain(e, b) ==
    /\ b > Cursor(e)
    /\ Predecessor(b) <= Cursor(e)
    /\ Predecessor(b) >= LatestStored(e)

StreamPos(e, n) == IF \E b \in Published(e) : b >= n THEN Min({b \in Published(e) : b >= n}) ELSE published + 1

StreamIdle == streamNext = 0

StreamBatch == StreamPos(streamEco, streamNext)

Init ==
    /\ ecoOf = [b \in Batches |-> IdleEcosystem]
    /\ published = 0
    /\ brainFloor = 0
    /\ stored = {}
    /\ blocks = {}
    /\ skips = {}
    /\ ledgered = {}
    /\ subscribed = InitiallySubscribed
    /\ detLast = [e \in Ecosystems |-> 0]
    /\ detAlerts = {}
    /\ primed = TRUE
    /\ streamEco = IdleEcosystem
    /\ streamNext = 0
    /\ pendingDetector = 0
    /\ provisional = 0
    /\ appended = 0
    /\ synced = {}
    /\ received = {}
    /\ connected = TRUE
    /\ inFlight = [f \in FlushIds |-> {}]
    /\ inFlightSeqs = [e \in Entries |-> 0]
    /\ net = {}
    /\ maxCursor = [e \in Ecosystems |-> 0]
    /\ sentEver = {}
    /\ verifiedHead = 0

Verified(b) == verifiedHead' = IF b > verifiedHead THEN b ELSE verifiedHead

TrackCursor(e, st, sk) ==
    LET reached == Max({b \in st : ecoOf[b] = e} \cup {s.floor : s \in {k \in sk : k.eco = e}})
    IN maxCursor' = [maxCursor EXCEPT ![e] = IF reached > @ THEN reached ELSE @]

BrainPublishes(e) ==
    /\ published < MaxBatch
    /\ published' = published + 1
    /\ ecoOf' = [ecoOf EXCEPT ![published + 1] = e]
    /\ UNCHANGED <<brainFloor, nsDurable, nsVolatile, auditDurable, auditVolatile, ghostVars>>

BrainRetentionAdvances ==
    /\ brainFloor < published
    /\ brainFloor' = brainFloor + 1
    /\ UNCHANGED <<ecoOf, published, nsDurable, nsVolatile, auditDurable, auditVolatile, ghostVars>>

OpenStream(e, from) ==
    /\ streamEco' = e
    /\ streamNext' = from

RecordFloorSkip(e, floor) ==
    /\ floor > Cursor(e)
    /\ ledgered' = ledgered \cup {Skip(e, Cursor(e), floor)}
    /\ skips' = skips \cup {Skip(e, Cursor(e), floor)}
    /\ TrackCursor(e, stored, skips \cup {Skip(e, Cursor(e), floor)})

SyncOnce(e) ==
    /\ e \in subscribed
    /\ primed
    /\ StreamIdle
    /\ provisional = 0
    /\ \/ /\ Cursor(e) >= EvictedThrough(e)
          /\ StreamPos(e, Cursor(e) + 1) <= published
          /\ OpenStream(e, Cursor(e) + 1)
          /\ UNCHANGED provisional
       \/ \E claim \in OfferedFloors :
          /\ AcceptsFloor(claim, e)
          /\ provisional' = claim.floor
          /\ OpenStream(e, claim.floor + 1)
    /\ UNCHANGED <<brainVars, nsDurable, detLast, detAlerts, primed, pendingDetector, auditDurable, auditVolatile, ghostVars>>

ConfirmFloor ==
    /\ provisional # 0
    /\ ~StreamIdle
    /\ pendingDetector = 0
    /\ StreamBatch <= published
    /\ StreamBatch > brainFloor
    /\ StreamBatch >= provisional
    /\ Predecessor(StreamBatch) <= provisional
    /\ RecordFloorSkip(streamEco, provisional)
    /\ Verified(StreamBatch)
    /\ provisional' = 0
    /\ UNCHANGED <<brainVars, stored, blocks, subscribed, detLast, detAlerts, primed, streamEco, streamNext, pendingDetector, auditDurable, auditVolatile, sentEver>>

Apply ==
    /\ ~StreamIdle
    /\ provisional = 0
    /\ pendingDetector = 0
    /\ StreamBatch <= published
    /\ StreamBatch > brainFloor
    /\ LET e == streamEco
           b == StreamBatch
           persists == b > Cursor(e)
           fresh == b > detLast[e]
           alerts == IF fresh THEN {b} \cap Colliding ELSE {b} \cap detAlerts
       IN /\ persists => ContinuesChain(e, b)
          /\ stored' = IF persists THEN stored \cup {b} ELSE stored
          /\ blocks' = blocks \cup alerts
          /\ TrackCursor(e, stored', skips)
          /\ Verified(b)
          /\ IF fresh
             THEN /\ pendingDetector' = b
                  /\ UNCHANGED streamNext
             ELSE /\ streamNext' = b + 1
                  /\ UNCHANGED pendingDetector
    /\ UNCHANGED <<brainVars, skips, ledgered, subscribed, detLast, detAlerts, primed, streamEco, provisional, auditDurable, auditVolatile, sentEver>>

DetectorIngests ==
    /\ pendingDetector # 0
    /\ detLast' = [detLast EXCEPT ![ecoOf[pendingDetector]] = pendingDetector]
    /\ detAlerts' = detAlerts \cup ({pendingDetector} \cap Colliding)
    /\ streamNext' = pendingDetector + 1
    /\ pendingDetector' = 0
    /\ UNCHANGED <<brainVars, nsDurable, primed, streamEco, provisional, auditDurable, auditVolatile, ghostVars>>

StreamEnds ==
    /\ ~StreamIdle
    /\ pendingDetector = 0
    /\ \/ StreamBatch > published
       \/ StreamBatch <= brainFloor
       \/ provisional # 0 /\ provisional <= Cursor(streamEco)
    /\ streamEco' = IdleEcosystem
    /\ streamNext' = 0
    /\ provisional' = 0
    /\ UNCHANGED <<brainVars, nsDurable, detLast, detAlerts, primed, pendingDetector, auditDurable, auditVolatile, ghostVars>>

Prime ==
    /\ ~primed
    /\ detLast' = [e \in Ecosystems |-> Max(Stored(e))]
    /\ detAlerts' = {b \in stored \cap Colliding : ecoOf[b] \in subscribed}
    /\ blocks' = blocks \cup {b \in stored \cap Colliding : ecoOf[b] \in subscribed}
    /\ primed' = TRUE
    /\ UNCHANGED <<brainVars, stored, skips, ledgered, subscribed, streamEco, streamNext, pendingDetector, provisional, auditDurable, auditVolatile, ghostVars>>

OfflineImport(e, b) ==
    /\ b \in Published(e)
    /\ b \notin stored
    /\ ContinuesChain(e, b)
    /\ stored' = stored \cup {b}
    /\ blocks' = IF e \in subscribed THEN blocks \cup ({b} \cap Colliding) ELSE blocks
    /\ TrackCursor(e, stored \cup {b}, skips)
    /\ Verified(b)
    /\ UNCHANGED <<brainVars, skips, ledgered, subscribed, nsVolatile, auditDurable, auditVolatile, sentEver>>

Release(f) ==
    /\ inFlight' = [inFlight EXCEPT ![f] = {}]
    /\ inFlightSeqs' = [e \in Entries |-> IF inFlightSeqs[e] = f THEN 0 ELSE inFlightSeqs[e]]

Append ==
    /\ appended < MaxEntry
    /\ appended' = appended + 1
    /\ UNCHANGED <<brainVars, nsDurable, nsVolatile, synced, received, auditVolatile, ghostVars>>

Eligible == {e \in 1..appended : e \notin synced /\ inFlightSeqs[e] = 0}

Unreferenced(f) ==
    /\ inFlight[f] = {}
    /\ \A e \in Entries : inFlightSeqs[e] # f
    /\ \A m \in net : m.id # f

SendBatch ==
    /\ connected
    /\ Eligible # {}
    /\ \E f \in FlushIds :
        /\ Unreferenced(f)
        /\ \A g \in FlushIds : Unreferenced(g) => f <= g
        /\ inFlight' = [inFlight EXCEPT ![f] = Eligible]
        /\ inFlightSeqs' = [e \in Entries |-> IF e \in Eligible THEN f ELSE inFlightSeqs[e]]
        /\ net' = net \cup {FlushMsg(f, Eligible)}
    /\ sentEver' = sentEver \cup Eligible
    /\ UNCHANGED <<brainVars, nsDurable, nsVolatile, auditDurable, connected, maxCursor, verifiedHead>>

ControlPlaneIngests ==
    /\ \E m \in net :
        /\ m.kind = "flush"
        /\ received' = received \cup m.seqs
        /\ net' = (net \ {m}) \cup {AckMsg(m.id, m.seqs)}
    /\ UNCHANGED <<brainVars, nsDurable, nsVolatile, appended, synced, connected, inFlight, inFlightSeqs, ghostVars>>

Acknowledge ==
    /\ \E m \in net :
        /\ m.kind = "ack"
        /\ synced' = synced \cup m.seqs
        /\ Release(m.id)
        /\ net' = net \ {m}
    /\ UNCHANGED <<brainVars, nsDurable, nsVolatile, appended, received, connected, ghostVars>>

ExpireUnacknowledged ==
    /\ \E f \in FlushIds :
        /\ inFlight[f] # {}
        /\ Release(f)
    /\ UNCHANGED <<brainVars, nsDurable, nsVolatile, auditDurable, connected, net, ghostVars>>

LinkDropsMessage ==
    /\ \E m \in net : net' = net \ {m}
    /\ UNCHANGED <<brainVars, nsDurable, nsVolatile, auditDurable, connected, inFlight, inFlightSeqs, ghostVars>>

DropSession ==
    /\ connected' = FALSE
    /\ net' = {}
    /\ inFlight' = [f \in FlushIds |-> {}]
    /\ inFlightSeqs' = [e \in Entries |-> 0]

Disconnect ==
    /\ connected
    /\ DropSession
    /\ UNCHANGED <<brainVars, nsDurable, nsVolatile, auditDurable, ghostVars>>

Reconnect ==
    /\ ~connected
    /\ connected' = TRUE
    /\ UNCHANGED <<brainVars, nsDurable, nsVolatile, auditDurable, inFlight, inFlightSeqs, net, ghostVars>>

RestartEdge ==
    /\ detLast' = [e \in Ecosystems |-> 0]
    /\ detAlerts' = {}
    /\ primed' = FALSE
    /\ streamEco' = IdleEcosystem
    /\ streamNext' = 0
    /\ pendingDetector' = 0
    /\ provisional' = 0
    /\ DropSession

EdgeRestarts ==
    /\ RestartEdge
    /\ UNCHANGED <<brainVars, nsDurable, auditDurable, ghostVars>>

SubscribeEcosystem(e) ==
    /\ e \notin subscribed
    /\ subscribed' = subscribed \cup {e}
    /\ RestartEdge
    /\ UNCHANGED <<brainVars, stored, blocks, skips, ledgered, auditDurable, ghostVars>>

Next ==
    \/ \E e \in Ecosystems : BrainPublishes(e)
    \/ BrainRetentionAdvances
    \/ \E e \in Ecosystems : SyncOnce(e)
    \/ ConfirmFloor
    \/ Apply
    \/ DetectorIngests
    \/ StreamEnds
    \/ Prime
    \/ Append
    \/ SendBatch
    \/ ControlPlaneIngests
    \/ Acknowledge
    \/ ExpireUnacknowledged
    \/ LinkDropsMessage
    \/ Disconnect
    \/ Reconnect
    \/ EdgeRestarts
    \/ \E e \in Ecosystems : SubscribeEcosystem(e)
    \/ \E e \in Ecosystems, b \in Batches : OfflineImport(e, b)

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ ecoOf \in [Batches -> Ecosystems]
    /\ published \in 0..MaxBatch
    /\ brainFloor \in 0..MaxBatch
    /\ stored \subseteq Batches
    /\ blocks \subseteq Colliding
    /\ skips \subseteq Skips
    /\ ledgered \subseteq Skips
    /\ subscribed \subseteq Ecosystems
    /\ detLast \in [Ecosystems -> 0..MaxBatch]
    /\ detAlerts \subseteq Colliding
    /\ primed \in BOOLEAN
    /\ streamEco \in Ecosystems
    /\ streamNext \in 0..(MaxBatch + 1)
    /\ pendingDetector \in 0..MaxBatch
    /\ provisional \in 0..MaxBatch
    /\ appended \in 0..MaxEntry
    /\ synced \subseteq Entries
    /\ received \subseteq Entries
    /\ connected \in BOOLEAN
    /\ inFlight \in [FlushIds -> SUBSET Entries]
    /\ inFlightSeqs \in [Entries -> 0..MaxFlush]
    /\ net \subseteq Messages
    /\ maxCursor \in [Ecosystems -> 0..MaxBatch]
    /\ sentEver \subseteq Entries
    /\ verifiedHead \in 0..MaxBatch

BlockPersistedBeforeDetectorAdvance == detAlerts \subseteq blocks

CursorNeverRegresses == \A e \in Ecosystems : Cursor(e) = maxCursor[e]

PersistedCursorBackedBySignedBatch == \A e \in Ecosystems : Cursor(e) <= verifiedHead

FloorSkipsBackedByBrainEviction == \A s \in skips : s.floor <= EvictedThrough(s.eco)

NoSilentGap ==
    \A e \in subscribed : \A b \in Published(e) :
        b <= Cursor(e) => b \in stored \/ Ledgered(e, b)

CollisionsBelowCursorBlockedOrLedgered ==
    primed /\ StreamIdle =>
        \A e \in subscribed : \A b \in Published(e) \cap Colliding :
            b <= Cursor(e) => b \in blocks \/ Ledgered(e, b)

AckOnlyMarksInFlightEntries == synced \subseteq sentEver

DeliveredEntriesNeverDropped ==
    \A e \in 1..appended :
        \/ e \in received
        \/ /\ e \notin synced
           /\ inFlightSeqs[e] # 0 => e \in inFlight[inFlightSeqs[e]]
=============================================================================
