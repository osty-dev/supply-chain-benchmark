------------------------- MODULE IntelBundleAndCutover -------------------------
EXTENDS Naturals, Sequences, FiniteSets

CONSTANTS MaxSeq, OverrideIds

Top == 1
Sevs == 0..Top
Seqs == 1..MaxSeq
Signers == {"none", "classical", "hybrid"}
Kinds == {"none", "auto", "override"}

Rec(k, s, c, i) == [kind |-> k, sev |-> s, canary |-> c, ovr |-> i]
NoRec == Rec("none", 0, FALSE, 0)
AutoRec(s, c) == Rec("auto", s, c, 0)
OverrideRec(i, s) == Rec("override", s, FALSE, i)
Recs == [kind : Kinds, sev : Sevs, canary : BOOLEAN, ovr : OverrideIds \cup {0}]

Bundle(i, s, p, signer, d, r) == [id |-> i, seq |-> s, prev |-> p, signer |-> signer, declares |-> d, rec |-> r]
None == Bundle(0, 0, 0, "none", FALSE, NoRec)
Genesis == Bundle(1, 1, 0, "classical", FALSE, NoRec)
Bundles == [id : 0..(10 + MaxSeq), seq : 0..MaxSeq, prev : 0..(10 + MaxSeq), signer : Signers, declares : BOOLEAN, rec : Recs]
Rows == [sev : Sevs, canary : BOOLEAN, ovr : OverrideIds \cup {0}]

VARIABLES chain, bsev, bcanary, bovr, used, ovrSev, brainCut,
          head, held, cut, row, consumed,
          maxHead, firstHeld, firstCut, applied, canarySeen

brainVars == <<chain, bsev, bcanary, bovr, used, ovrSev, brainCut>>
edgeVars == <<head, held, cut, row, consumed>>
ghostVars == <<maxHead, firstHeld, firstCut, applied, canarySeen>>
vars == <<brainVars, edgeVars, ghostVars>>

Max(a, b) == IF a >= b THEN a ELSE b
Min(a, b) == IF a <= b THEN a ELSE b

Edge == [head |-> head, held |-> held, cut |-> cut, row |-> row, consumed |-> consumed, applied |-> applied, canarySeen |-> canarySeen]

SigOK(e, b) ==
    IF e.cut # 0 /\ b.seq >= e.cut
    THEN b.signer = "hybrid"
    ELSE b.declares => b.signer = "hybrid"

RecordOK(e, r) ==
    CASE r.kind = "auto" -> r.sev >= e.row.sev
      [] r.kind = "override" -> r.ovr \notin e.consumed \/ e.row.ovr = r.ovr
      [] OTHER -> TRUE

ApplyRecord(e, r) ==
    CASE r.kind = "auto" ->
            [e EXCEPT !.row = [sev |-> r.sev, canary |-> e.row.canary \/ r.canary, ovr |-> 0],
                      !.canarySeen = e.canarySeen \/ r.canary]
      [] r.kind = "override" /\ e.row.ovr # r.ovr ->
            LET clears == r.sev # Top
            IN [e EXCEPT !.row = [sev |-> r.sev, canary |-> IF clears THEN FALSE ELSE e.row.canary, ovr |-> r.ovr],
                         !.consumed = e.consumed \cup {r.ovr},
                         !.applied = [e.applied EXCEPT ![r.ovr] = Min(@ + 1, 2)],
                         !.canarySeen = IF clears THEN FALSE ELSE e.canarySeen]
      [] OTHER -> e

Linkable(e, b) ==
    /\ e.held[b.seq] = None
    /\ b.seq = e.head + 1
    /\ e.held[e.head].id = b.prev
    /\ SigOK(e, b)

Ingest(e, b, strict) ==
    IF e.held[b.seq] = b THEN [ok |-> TRUE, e |-> e]
    ELSE IF ~Linkable(e, b) THEN [ok |-> FALSE, e |-> e]
    ELSE IF strict /\ ~RecordOK(e, b.rec) THEN [ok |-> FALSE, e |-> e]
    ELSE LET linked == [e EXCEPT !.head = b.seq,
                                 !.held = [@ EXCEPT ![b.seq] = b],
                                 !.cut = IF b.declares /\ e.cut = 0 THEN b.seq ELSE e.cut]
         IN [ok |-> TRUE, e |-> IF RecordOK(e, b.rec) THEN ApplyRecord(linked, b.rec) ELSE linked]

RECURSIVE IngestAll(_, _)
IngestAll(e, bs) ==
    IF bs = <<>> THEN [ok |-> TRUE, e |-> e]
    ELSE LET r == Ingest(e, Head(bs), TRUE)
         IN IF r.ok THEN IngestAll(r.e, Tail(bs)) ELSE r

Import(e, bs) == LET r == IngestAll(e, bs) IN IF r.ok THEN r.e ELSE e

SetEdge(e) ==
    /\ head' = e.head
    /\ held' = e.held
    /\ cut' = e.cut
    /\ row' = e.row
    /\ consumed' = e.consumed
    /\ applied' = e.applied
    /\ canarySeen' = e.canarySeen
    /\ maxHead' = Max(maxHead, e.head)
    /\ firstHeld' = [s \in Seqs |-> IF firstHeld[s] = None THEN e.held[s] ELSE firstHeld[s]]
    /\ firstCut' = IF firstCut = 0 THEN e.cut ELSE firstCut

Forged(s, r) == Bundle(10 + s, s, held[s - 1].id, "classical", FALSE, r)
ForgedRecs == {AutoRec(Top, FALSE)} \cup {OverrideRec(i, ovrSev[i]) : i \in used}

Init ==
    /\ chain = <<Genesis>>
    /\ bsev = 0
    /\ bcanary = FALSE
    /\ bovr = 0
    /\ used = {}
    /\ ovrSev = [i \in OverrideIds |-> 0]
    /\ brainCut = 0
    /\ head = 1
    /\ held = [s \in Seqs |-> IF s = 1 THEN Genesis ELSE None]
    /\ cut = 0
    /\ row = [sev |-> 0, canary |-> FALSE, ovr |-> 0]
    /\ consumed = {}
    /\ maxHead = 1
    /\ firstHeld = [s \in Seqs |-> IF s = 1 THEN Genesis ELSE None]
    /\ firstCut = 0
    /\ applied = [i \in OverrideIds |-> 0]
    /\ canarySeen = FALSE

Publish(r, d) ==
    LET s == Len(chain) + 1
        signer == IF brainCut # 0 \/ d THEN "hybrid" ELSE "classical"
    IN /\ s <= MaxSeq
       /\ chain' = Append(chain, Bundle(s, s, s - 1, signer, d, r))
       /\ brainCut' = IF d THEN s ELSE brainCut

BrainPublishes ==
    /\ \E d \in IF brainCut = 0 THEN BOOLEAN ELSE {FALSE} :
        \/ /\ d
           /\ Publish(NoRec, d)
           /\ UNCHANGED <<bsev, bcanary, bovr, used, ovrSev>>
        \/ \E s \in Sevs, c \in BOOLEAN :
            /\ s >= bsev
            /\ bcanary => c
            /\ c => s = Top
            /\ Publish(AutoRec(s, c), d)
            /\ bsev' = s
            /\ bcanary' = c
            /\ bovr' = 0
            /\ UNCHANGED <<used, ovrSev>>
        \/ \E i \in OverrideIds \ used, s \in Sevs :
            /\ \A j \in OverrideIds \ used : i <= j
            /\ Publish(OverrideRec(i, s), d)
            /\ bsev' = s
            /\ bcanary' = (bcanary /\ s = Top)
            /\ bovr' = i
            /\ used' = used \cup {i}
            /\ ovrSev' = [ovrSev EXCEPT ![i] = s]
        \/ /\ bovr # 0
           /\ Publish(OverrideRec(bovr, ovrSev[bovr]), d)
           /\ UNCHANGED <<bsev, bcanary, bovr, used, ovrSev>>
        \/ \E i \in used \ {bovr} :
            /\ Publish(OverrideRec(i, ovrSev[i]), d)
            /\ UNCHANGED <<bsev, bcanary, bovr, used, ovrSev>>
    /\ UNCHANGED <<edgeVars, ghostVars>>

DeliverOnline ==
    /\ \E s \in 1..Len(chain) : SetEdge(Ingest(Edge, chain[s], FALSE).e)
    /\ UNCHANGED brainVars

AttackerDeliversOnline ==
    /\ \E s \in 2..Min(head + 1, MaxSeq), r \in ForgedRecs :
        SetEdge(Ingest(Edge, Forged(s, r), FALSE).e)
    /\ UNCHANGED brainVars

XRayReplay ==
    /\ \E s \in Seqs :
        /\ held[s] # None
        /\ SetEdge(Ingest(Edge, held[s], FALSE).e)
    /\ UNCHANGED brainVars

AirgapExportImport ==
    /\ \E from \in 1..Len(chain), to \in 1..Len(chain) :
        /\ from <= to
        /\ SetEdge(Import(Edge, SubSeq(chain, from, to)))
    /\ UNCHANGED brainVars

AttackerAirgapImport ==
    /\ \E s \in 2..Min(head + 1, MaxSeq), r \in ForgedRecs :
        SetEdge(Import(Edge, <<Forged(s, r)>>))
    /\ UNCHANGED brainVars

EdgeRestarts ==
    /\ UNCHANGED <<brainVars, edgeVars, ghostVars>>

Next ==
    \/ BrainPublishes
    \/ DeliverOnline
    \/ AttackerDeliversOnline
    \/ XRayReplay
    \/ AirgapExportImport
    \/ AttackerAirgapImport
    \/ EdgeRestarts

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ chain \in Seq(Bundles)
    /\ Len(chain) <= MaxSeq
    /\ bsev \in Sevs
    /\ bcanary \in BOOLEAN
    /\ bovr \in OverrideIds \cup {0}
    /\ used \subseteq OverrideIds
    /\ ovrSev \in [OverrideIds -> Sevs]
    /\ brainCut \in 0..MaxSeq
    /\ head \in Seqs
    /\ held \in [Seqs -> Bundles]
    /\ cut \in 0..MaxSeq
    /\ row \in Rows
    /\ consumed \subseteq OverrideIds
    /\ maxHead \in Seqs
    /\ firstCut \in 0..MaxSeq
    /\ applied \in [OverrideIds -> 0..2]
    /\ canarySeen \in BOOLEAN

NoForkAccepted == \A s \in Seqs : held[s] # None => held[s] = firstHeld[s]

HeadNeverRegresses == head = maxHead

CutoverNeverReverts == firstCut # 0 => cut = firstCut

NoClassicalAcceptedAtOrAfterCutover ==
    \A s \in Seqs : (cut # 0 /\ s >= cut /\ held[s] # None) => held[s].signer = "hybrid"

CanaryEvidenceSticky == canarySeen => row.canary

OverrideAppliedAtMostOnce == \A i \in OverrideIds : applied[i] <= 1
=============================================================================
