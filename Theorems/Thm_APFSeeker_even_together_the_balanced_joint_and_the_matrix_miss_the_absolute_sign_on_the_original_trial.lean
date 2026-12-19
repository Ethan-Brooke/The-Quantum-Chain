/-
APF Foundation Ledger — private research, Seeker 291
name: APFSeeker_even_together_the_balanced_joint_and_the_matrix_miss_the_absolute_sign_on_the_original_trial
title: Even together the balanced joint and the matrix miss the absolute sign on the original trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and 278, rows 2272 and 2277, records 218, 221 and 230 at e6e14ea4.
statement: Even together the balanced joint and the matrix miss the absolute sign on the original trial. Separate worlds. Every transfer and reference used as a mathematical comparison is explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_one_turn_one_make_and_one_read_test_the_supplied_heading_at_one_record
import Theorems.Thm_APFSeeker_the_K4_end_forgets_which_separately_presented_ring_took_the_turn
import Theorems.Thm_APFSeeker_a_common_half_turn_preserves_the_K5_matrix_and_the_entire_profile_but_reverses_the_fixed_reference_answer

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

theorem jointFixed (p q : V3) (f g : Fin 4 → NumG) (hf : follows f) (hg : follows g)
    (a : Pair) :
    separate f g a = separate f g (jPhase (jPhase a)) := by
  have e : a.1 + a.2 = (jPhase (jPhase a)).1 + (jPhase (jPhase a)).2 := by
    revert a
    decide +kernel
  exact (bySum p q f g hf hg a.1 a.2).trans
    ((congrArg (fun i => separate f g (0,i)) e).trans
      (bySum p q f g hf hg _ _).symm)

theorem changes {a : Pair} (h : served C hr b u x a) :
    let w := jPath (jPath u)
    let z := jRoom (jRoom x)
    served C hr b w z (jPhase (jPhase a)) ∧ z.1 = x.1 ∧
    (allowed C b u ↔ ¬ allowed C b w) ∧
    (allowed C b u → Complete C hr b (offer u) x) ∧
    (allowed C b w → Complete C hr b (offer w) z) ∧
    charge (offer u) = keys ∧ charge (offer w) = keys := by
  have r := jPaid (jPaid h)
  have l := fixedRead h
  have t := fixedRead r
  refine ⟨r,rfl,?_,fun e => l.2.1 (l.1.mp e),fun e => t.2.1 (t.1.mp e),l.2.2,t.2.2⟩
  have flip : ∀ d : Pair, opens d ↔ ¬ opens (jPhase (jPhase d)) := by
    unfold opens
    decide +kernel
  exact l.1.trans ((flip a).trans (not_congr t.1.symm))

theorem noCombined {a : Pair} (h : served C hr b u x a)
    (p q : V3) (f g : Fin 4 → NumG) (hf : follows f) (hg : follows g)
    (k : Fin 3) (rec : Rc → Bool)
    (D : TiedGrid.St → Joint2 → Matrix (Fin 2) (Fin 2) ℂ →
      (WordFrom APFTwoG.MarkWorld.Fr k → Prop) → Prop) :
    ¬ (∀ (w : LocalWord) (z : Room) (d : Pair), served C hr b w z d →
      (D z.1 (separate f g d) (matrixOf (asOne z))
        (APFTwoG.MarkWorld.InClass k (rec,asOne z)) ↔ allowed C b w)) := by
  intro good
  have r := changes h
  obtain ⟨m,e,_⟩ := invisible h.2.2 r.1.2.2 rec k
  have l := good u x a h
  have t := good _ _ _ r.1
  rw [r.2.1,← jointFixed p q f g hf hg,← m,← e] at t
  have bad : allowed C b (jPath (jPath u)) ↔ ¬ allowed C b (jPath (jPath u)) :=
    (t.symm.trans l).trans r.2.2.1
  exact not_iff_self bad.symm

end Seeker.Destination291
