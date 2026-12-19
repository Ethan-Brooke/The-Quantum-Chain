/-
APF Foundation Ledger — private research, Seeker 291
name: APFSeeker_the_K4_end_forgets_which_separately_presented_ring_took_the_turn
title: The K4 end forgets which separately presented ring took the turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and 278, rows 2272 and 2277, records 218, 221 and 230 at e6e14ea4.
statement: The K4 end forgets which separately presented ring took the turn. Separate worlds. Every transfer and reference used as a mathematical comparison is explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TwoWaysToPresentTheServedRingsAndTheQuestionAtTheDestination
import Theorems.Thm_APFSib_the_K4_end_restated_on_two_whole_gaussian_numbers_per_heading_so_the_turn_rules_four_part_number_is_not_reached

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
open APFSib.TheK4EndOnTwoGaussianNumbers

/-- Use exactly the transport equalities in row 2272. -/
theorem transfer (p q : V3) (f g : Fin 4 → NumG) (hf : follows f) (hg : follows g)
    (i j : Fin 4) :
    separate f g (i+1,j) = separate f g (i,j+1) ∧
    separate f g (i+1,j) = jquarter (separate f g (i,j)) := by
  have e := (the_K4_end_at_a_pair_of_places p q).2.2.2.2.2.1 (f i) (g j)
  change pairOf (f (i+1)) (g j) = pairOf (f i) (g (j+1)) ∧
    pairOf (f (i+1)) (g j) = jquarter (pairOf (f i) (g j))
  rw [hf i,hg j]
  exact ⟨e.1.trans e.2.symm,e.1⟩

theorem bySum (p q : V3) (f g : Fin 4 → NumG) (hf : follows f) (hg : follows g)
    (i j : Fin 4) :
    separate f g (i,j) = separate f g (0,i+j) := by
  have h := fun a b => (transfer p q f g hf hg a b).1
  fin_cases i
  · change separate f g (0,j) = separate f g (0,0+j)
    rw [zero_add]
  · change separate f g (0+1,j) = separate f g (0,1+j)
    rw [h 0 j,add_comm j]
  · change separate f g (1+1,j) = separate f g (0,2+j)
    exact (h 1 j).trans ((h 0 (j+1)).trans (congrArg (fun k => separate f g (0,k)) (show j+1+1=2+j by revert j; decide)))
  · change separate f g (2+1,j) = separate f g (0,3+j)
    exact (h 2 j).trans ((h 1 (j+1)).trans ((h 0 (j+1+1)).trans (congrArg (fun k => separate f g (0,k)) (show j+1+1+1=3+j by revert j; decide))))

theorem noSeparate (p q : V3) (d : Distinction C hr b u v x y)
    (f g : Fin 4 → NumG) (hf : follows f) (hg : follows g) (test : Joint2 → Prop) :
    ¬ ((test (separate f g (0,3)) ↔ allowed C b u) ∧
       (test (separate f g (3,0)) ↔ allowed C b v)) := by
  rintro ⟨l,r⟩
  apply Way278.necessary d _ _ test l r
  exact (bySum p q f g hf hg 0 3).trans (bySum p q f g hf hg 3 0).symm

end Seeker.Destination291
