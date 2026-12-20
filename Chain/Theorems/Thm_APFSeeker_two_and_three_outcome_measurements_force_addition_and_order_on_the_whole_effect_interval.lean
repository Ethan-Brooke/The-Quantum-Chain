/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_two_and_three_outcome_measurements_force_addition_and_order_on_the_whole_effect_interval
title: Two and three outcomes suffice for addition on compatible sums and order on every represented effect
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: Two and three outcomes suffice for addition on compatible sums and order on every represented effect. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_ThePreparedRayAndANormalizedAssignmentOnAtMostThreeOutcomes
import Theorems.Thm_APFSib_the_far_end_at_the_ends_of_record_the_occupants_fragment_on_n_rings_has_the_far_ends_sound_form_by_clause_11_and_trace_duality_and_its_effects_and_measurements_are_saturated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

set_option autoImplicit false

namespace Seeker.Odds313
open Matrix
open scoped ComplexOrder
open APFSib.K2Readout (state states_determine_the_order)
open APFSib.TheFarEndAtTheEnds
variable {n : ℕ}

variable {W : Mx n → ℝ}

theorem available (hn : 0 < n) {A : Mx n} (h : valid A) :
    ∃ e : OccEf n, e.1 = A :=
  (the_occupants_effects_are_exactly_the_positive_contractions hn A).mpr
    ⟨a_positive_matrix_of_the_readout_layer_is_positive_for_the_far_end h.1,
      a_positive_matrix_of_the_readout_layer_is_positive_for_the_far_end h.2⟩

theorem flipValid {A : Mx n} (h : valid A) : valid (1-A) :=
  ⟨h.2,by rw [sub_sub_cancel]; exact h.1⟩

theorem binary (hn : 0 < n) (h : small W) {A : Mx n} (a : valid A) :
    0 ≤ W A ∧ W A ≤ 1 ∧ W A + W (1-A) = 1 := by
  obtain ⟨x,hx⟩ := available hn a
  obtain ⟨y,hy⟩ := available hn (flipValid a)
  let m : OccMs n := ⟨2, ![x,y], by simp [Fin.sum_univ_two,hx,hy]⟩
  obtain ⟨all,total⟩ := h m (show 2 ≤ 3 by decide)
  have b : 0 ≤ W x.1 := all 0
  have c : 0 ≤ W y.1 := all 1
  have e : W x.1 + W y.1 = 1 := by simpa [m,Fin.sum_univ_two] using total
  rw [hx] at b e
  rw [hy] at c e
  exact ⟨b,by linarith,e⟩

theorem combine (hn : 0 < n) (h : small W) {A B : Mx n}
    (a : A.PosSemidef) (b : B.PosSemidef) (u : (1-(A+B)).PosSemidef) :
    W (A+B) = W A + W B := by
  have left : valid A := ⟨a,by rw [show 1-A = 1-(A+B)+B by abel]; exact u.add b⟩
  have right : valid B := ⟨b,by rw [show 1-B = 1-(A+B)+A by abel]; exact u.add a⟩
  have both : valid (A+B) := ⟨a.add b,u⟩
  obtain ⟨x,hx⟩ := available hn left
  obtain ⟨y,hy⟩ := available hn right
  obtain ⟨z,hz⟩ := available hn (flipValid both)
  let m : OccMs n := ⟨3, ![x,y,z], by simp [Fin.sum_univ_succ,hx,hy,hz]; abel⟩
  have e : W x.1 + (W y.1 + W z.1) = 1 := by
    simpa [m,Fin.sum_univ_succ] using (h m le_rfl).2
  rw [hx,hy,hz] at e
  linarith [(binary hn h both).2.2]

theorem monotone (hn : 0 < n) (h : small W) {A B : Mx n}
    (a : A.PosSemidef) (b : valid B) (le : (B-A).PosSemidef) : W A ≤ W B := by
  have d : valid (B-A) := ⟨le,by rw [show 1-(B-A) = 1-B+A by abel]; exact b.2.add a⟩
  have e := combine hn h a le (by rw [add_sub_cancel]; exact b.2)
  rw [add_sub_cancel] at e
  linarith [(binary hn h d).1]

end Seeker.Odds313
