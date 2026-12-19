/-
APF Foundation Ledger — private research, Seeker 291
name: APFSeeker_one_reference_sign_finishes_the_reading_but_the_common_incoming_field_cannot_supply_it
title: One reference sign finishes the reading but the common incoming field cannot supply it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and 278, rows 2272 and 2277, records 218, 221 and 230 at e6e14ea4.
statement: One reference sign finishes the reading but the common incoming field cannot supply it. Separate worlds. Every transfer and reference used as a mathematical comparison is explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_actual_matrix_and_a_balanced_product_determine_the_two_phases_up_to_one_common_sign
import Theorems.Thm_APFSeeker_all_sixteen_phase_pairs_and_the_two_order_tests_are_available_on_the_original_serving_trial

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
open APFPaper6
open APFSib.TwentyNovember

theorem signedIff {a d : Pair} (h : served C hr b u x a) (k : served C hr b v y d)
    (p q : V3) (ψ φ : V3 → Num4) (l : ψ p = reading x) (r : φ p = reading y) :
    (separate embedding embedding a = separate embedding embedding d ∧
      matrixOf (asOne x) = matrixOf (asOne y) ∧
      (reference p ψ < 0 ↔ reference p φ < 0)) ↔ a = d := by
  rw [(readsSign h p ψ l).2,(readsSign k p φ r).2]
  change (_ ∧ _ ∧ (InClass C gTwo (launch b) ⟨gTwo,offer u⟩ ↔
    InClass C gTwo (launch b) ⟨gTwo,offer v⟩)) ↔ _
  rw [(fixedRead h).1,(fixedRead k).1,← and_assoc,classification h.2.2 k.2.2 p q]
  have f : ∀ i j : Pair,
      ((j = i ∨ j = jPhase (jPhase i)) ∧ (opens i ↔ opens j)) ↔ i = j := by
    unfold opens
    decide +kernel
  exact f a d

theorem calibratedFails (h : Distinction C hr b u v x y) (rec : Rc → Bool) (k : Fin 3) :
    let w := jPath (jPath u)
    let z := jRoom (jRoom x)
    served C hr b w z (2,1) ∧ z.1 = x.1 ∧
    accepts rec k true (asOne z) ∧ ¬ allowed C b w ∧
    matrixOf (asOne z) = matrixOf (asOne x) := by
  have t := changes h.1
  have f := invisible h.1.2.2 t.1.2.2 rec k
  refine ⟨t.1,t.2.1,?_,t.2.2.1.mp h.2.2.2.1.2.1,f.1.symm⟩
  exact (iff_of_eq (congrFun f.2.1 (question k true))).mp (compare h rec k).1

theorem noArrival (h : Distinction C hr b u v x y)
    {g : Ctx} (w : Word Fr gTwo g) {z z' : St g}
    (l : Executes step w x z) (r : Executes step w y z')
    (supply : TiedGrid.St → V3 → Num4) :
    (∀ (t : List (Fin 3)) (p : V3) (hd : Bool) (e : V3 → Num4),
      countAt p hd (ticks t (supply z.1)) e = countAt p hd (ticks t (supply z'.1)) e) ∧
    ∀ p : V3, ¬ (supply z.1 p = reading x ∧ supply z'.1 p = reading y) := by
  have eq := congrArg supply (Way278.common w h.2.2.1 l r)
  refine ⟨one_field_gives_the_same_counts_now_and_later _ _ eq,fun p e => ?_⟩
  exact Way278.necessary h _ _ (fun ψ => reference p ψ < 0)
    (readsSign h.1 p _ e.1).2 (readsSign h.2.1 p _ e.2).2 eq

end Seeker.Destination291
