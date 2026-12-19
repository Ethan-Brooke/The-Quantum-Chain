/-
APF Foundation Ledger — private research, Seeker 291
name: APFSeeker_TwoWaysToPresentTheServedRingsAndTheQuestionAtTheDestination
title: Two ways to present the served rings and the question at the destination
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and 278, rows 2272 and 2277, records 218, 221 and 230 at e6e14ea4.
statement: Two ways to present the served rings and the question at the destination. Separate worlds. Every transfer and reference used as a mathematical comparison is explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_original_trial_separates_the_orders_at_the_marks_but_no_traveling_grid_observation_can_do_so
import Theorems.Thm_APFSib_at_P9s_charge_site_a_number_is_exactly_what_counts_now_and_later_read_and_what_is_read_now_fixes_every_later_count
import Theorems.Thm_APFSib_the_K5_end_restated_on_two_whole_gaussian_numbers_per_heading_so_the_turn_rules_four_part_number_is_not_reached
import Definitions.Def_APFTwoG_TwoWaysAtAPlaceOnTheTwoGaussianNumber

set_option autoImplicit false

namespace Seeker.Destination291

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Way278 (Distinction)
open APFPaper6.TurnRule3 (V3 Num4)
open APFTwoG (NumG)
open APFTwoG.TwoWays (Joint2 pairOf quarter jquarter)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open APFTwoG.Place (cpart)
open APFSib.TwentyNovember (countAt ticks)

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}
/-- Each factor is read from its own phase. Its value at zero remains arbitrary. -/
def follows (f : Fin 4 → NumG) : Prop := ∀ i, f (i+1) = quarter (f i)

def separate (f g : Fin 4 → NumG) (a : Pair) : Joint2 := pairOf (f a.1) (g a.2)

/-- The alternative dictionary puts the two sign pairs in the two headings of one way. -/
def asOne (s : Room) : NumG :=
  let q := reading s
  ⟨q.r,q.x,q.y,q.z⟩

noncomputable def matrixOf (q : NumG) := Matrix.vecMulVec (cpart q) (star (cpart q))

def allowed (C : NNReal) (b : Bool) (w : LocalWord) : Prop :=
  InClass C gTwo (launch b) ⟨gTwo,offer w⟩

/-- An offer entirely inside the supplied APFTwoG world. -/
def question (k : Fin 3) (hd : Bool) : WordFrom APFTwoG.MarkWorld.Fr k :=
  ⟨k+1,.cons (.cross k) (.cons (.mk (k+1) hd) (.single (.rd (k+1) hd)))⟩

def accepts (rec : Rc → Bool) (k : Fin 3) (hd : Bool) (q : NumG) : Prop :=
  APFTwoG.MarkWorld.InClass k (rec,q) (question k hd)

/-- A mathematical reference comparison on a field with a prescribed value at p. -/
def reference (p : V3) (ψ : V3 → Num4) : ℤ :=
  countAt p true ψ (APFPaper6.MarkGrid.onlyAt p ⟨1,0,0,0⟩)

end Seeker.Destination291
