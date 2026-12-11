/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_SharedWordsFromFocus85
title: The Seeker's shared words from his side-tree file Focus85, lifted with their original names
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Builder passes 516 to 518 (library L1), on the author's words to this seat of 2026-12-10:
 12:16 "yes" (survey and propose the library), 12:28 "proceed" (build it), 12:54 "proceed", and 15:02 "Yes" and
 15:34 "yes" (stage the other 28 L1 files for the tree after the 097 rows, the Seeker's six first). Lifted from the
 Seeker's side-tree file Focus85.lean: only the definitions his audited results share.
status: SUPPLIED definitions, the Seeker's, unchanged in meaning; nothing here is an input or a claim.
statement: the definitions Seeker.Source085.axis85, Seeker.Source085.back85, Seeker.Source085.fan85, Seeker.Source085.lane85, Seeker.Source085.route85.
note: Faithfulness: compared with library L1 (pass 517) by elaborated terms, which were compared with the side-tree
 originals in pass 517.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_SharedWordsFromIndependentPackets
import Definitions.Def_APFSeeker_SharedWordsFromSourceHandoff
import Definitions.Def_APFSeeker_SharedWordsFromTicksBeforePair
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (gainPair zeroJ JField)
open APFOne
open APFOne.TicksBeforePair (site)
open APFOne.IndependentInlet (Amp)


open APFPaper6.TwoWaysGrid (pairF tickFirst tickSecond)

open APFMark.Inside (twoModulators)

open APFPaper6.TwoWaysGrid (onlyAtJ)


open APFPaper6.TwoWaysGrid (swapJ)




namespace Seeker.Source085


open LawsOfForm (Expr value)
open APFMark.Inside (Wire drawCell runWire knockSecondWire knockSecond firstOf secondOf readsCell)
open APFPaper5.K1.SideAndRing (held)







open LawsOfForm (eightStep settle)
open APFMark.Inside (secondRingWire secondCellIn feedBack)





open APFPaper6.TwoWaysGrid (openAt madeF openFirstAt openSecondAt madeFirstF madeSecondF)



open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (opOn cmul)









open APFPaper6.TwoWays (Joint2)












open APFPaper6.TwoWays (pairOf quarter jquarter singlet)



open APFMark.Inside (knockFirst signZ)


/-- The integer, unnormalised inverse relay already used by D494.
    Expose its row so each independent incoming packet has a support proof. -/
def back85 (k : Fin 3) (f : V3 → Num4) (p : V3) : Num4 :=
  let u := f (MarkGrid.ahead k p)
  let v := f (MarkGrid.behind k p)
  ⟨u.r + v.y,u.x + v.z,u.x - v.z,v.y - u.r⟩
def fan85 (n : Num4) : V3 → Num4 :=
  back85 1 (back85 2 (back85 0 (MarkGrid.onlyAt site n)))
def axis85 (i : Bool) (s : Amp) : Num4 :=
  if i then ⟨0,0,s.1,s.2⟩ else ⟨s.1,s.2,0,0⟩
def lane85 (i : Bool) (s : Amp) := fan85 (axis85 i s)
def route85 := TicksBeforePair.ticks.append SourceHandoff.ingress
end Seeker.Source085

