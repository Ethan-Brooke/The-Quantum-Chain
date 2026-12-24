/-
name: APFSib_AnyStepOnTheRebuiltOccupantThatDoesThePlainThings
title: Any step on the rebuilt occupant that does the plain things
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the kept record tested (Closet sib/Research/The_kept_record_tested_2026-12-23), 23 December 2026, 19:20. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Steps, theTrees, CtOf, ringsAfter. A hold moves the rings and runs with nothing kept, and a drawing runs where its output reads marked and leaves the rings as they are.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFSib_the_closing_theorem_on_the_rebuilt_occupant_Paper_5s_six_items_together_on_members_of_every_number_of_rings_with_the_share_of_whole_bills_as_the_trace_rule
import Theorems.Thm_APFSib_K3_with_the_circle_exact_on_the_rebuilt_occupant_the_settled_families_of_loops_of_one_ring_are_SO2_and_the_other_clauses_together
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_with_each_question_carrying_its_own_fixed_reference_so_what_is_returned_is_of_the_merged_classes

set_option autoImplicit false

namespace APFSib.AnyStep

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable APFSib.K2OnTallies

open APFSib.K2OnTheOccupant APFSib.K2FixedClose

/-- **Any step at all that does the plain things.** -/
structure Steps (M : Made) where
  R : (g h : ℕ) → Fr g h → StM M g → StM M h → Prop
  /-- a hold, where it runs, moves the rings as that hold does -/
  does : ∀ {g} (h : Hold (g + 1)) (x y : StM M g), R g g (Fr.hold h) x y → y.1 = M.act g h x.1
  /-- with nothing kept, a hold runs -/
  runs : ∀ {g} (h : Hold (g + 1)) (x : StM M g), x.2 = ∅ → ∃ y, R g g (Fr.hold h) x y
  /-- and keeps nothing -/
  keepsNone : ∀ {g} (h : Hold (g + 1)) (x y : StM M g), x.2 = ∅ → R g g (Fr.hold h) x y → y.2 = ∅
  /-- a drawing runs exactly where its output reads marked -/
  drawnWhereMarked : ∀ {g} (o : Rd g) (x : StM M g), (∃ y, R g g (Fr.draw o) x y) ↔ readAgainst (M.outs g x.1) o = true
  /-- and leaves the rings as they are -/
  leaves : ∀ {g} (o : Rd g) (x y : StM M g), R g g (Fr.draw o) x y → y.1 = x.1

/-- The tree's own step is one of them. -/
def theTrees (M : Made) : Steps M where
  R := stepM M
  does := fun h x y r => by rw [r.1]
  runs := fun h x hx => ⟨(M.act _ h x.1, x.2), rfl, fun o ho => by rw [hx] at ho; exact absurd ho (Finset.notMem_empty o)⟩
  keepsNone := fun h x y hx r => by rw [r.1]; exact hx
  drawnWhereMarked := fun o x => ⟨fun ⟨_, r⟩ => r.2, fun h => ⟨(x.1, insert o x.2), rfl, h⟩⟩
  leaves := fun o x y r => by rw [r.1]

variable {M : Made}

/-- What a run can follow, by such a step, at the same bill and the same capacity. -/
abbrev CtOf (s : Steps M) (e : NNReal) (C : ℕ → NNReal) (g : ℕ) := Cont s.R resource (calibration e) C g

/-- The rings after some holds. -/
def ringsAfter {n : ℕ} (M : Made) (l : List (Hold n)) (z : M.X n) : M.X n := l.foldl (fun z h => M.act n (lift h) z) z

end APFSib.AnyStep
