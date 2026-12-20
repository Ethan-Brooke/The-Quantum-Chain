/-
APF Foundation Ledger — private research, Seeker 313
name: APFSeeker_one_excluded_outcome_fixes_all_weights_of_all_measurements_on_the_original_fragment
title: One dark complement fixes every probability on the occupant fragment from binary and ternary normalization
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 v2.31, original B01, B06, Sib 616, 620 and the original unit fragment, master 35114ec.
statement: One dark complement fixes every probability on the occupant fragment from binary and ternary normalization. The original world is supplied. The conditions on physical readings are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_single_dark_outcome_gives_an_upper_bound_for_every_other_outcome

set_option autoImplicit false

namespace Seeker.Odds313
open Matrix
open scoped ComplexOrder
open APFSib.K2Readout (state states_determine_the_order)
open APFSib.TheFarEndAtTheEnds
variable {n : ℕ}

theorem actual {A : Mx n} (e : OccEf n) (h : e.1 = A) : valid A := by
  subst A
  exact APFSib.K2Readout.effect_soundness _ e.2.2.1 e.2.2.2

theorem measured (x : OccSt n) (m : OccMs n) :
    (∀ i, 0 ≤ state x.1 (m.2.1 i).1) ∧
      ∑ i, state x.1 (m.2.1 i).1 = 1 := by
  refine ⟨fun i => ((m.2.1 i).2.2.2 x.1).1,?_⟩
  rw [← map_sum,m.2.2,x.2]

theorem compatible (x : OccSt n) :
    small (state x.1) ∧ state x.1 (1-ray x) = 0 := by
  refine ⟨fun m _ => measured x m,?_⟩
  rw [map_sub,x.2,(rayData x).2.2.2,sub_self]

theorem fixed {W : Mx n → ℝ} (hn : 0 < n) (h : small W)
    (x : OccSt n) (dark : W (1-ray x) = 0) {A : Mx n} (a : valid A) :
    W A = state x.1 A := by
  have b := upper hn h x dark (flipValid a)
  rw [map_sub,x.2] at b
  exact le_antisymm (upper hn h x dark a) (by linarith [(binary hn h a).2.2])

theorem criterion {W : Mx n → ℝ} (hn : 0 < n) (h : small W) (x : OccSt n) :
    W (1-ray x) = 0 ↔ ∀ e : OccEf n, W e.1 = (occupantFragment n).weight x e := by
  constructor
  · exact fun dark e => fixed hn h x dark (actual e rfl)
  · intro all
    obtain ⟨e,he⟩ := available hn (flipValid (rayData x).2.2.1)
    have a : W e.1 = state x.1 e.1 := all e
    rw [he] at a
    exact a.trans (compatible x).2

theorem everyOutcome {W : Mx n → ℝ} (hn : 0 < n) (h : small W) (x : OccSt n)
    (dark : W (1-ray x) = 0) (m : OccMs n) :
    (∀ i, W (m.2.1 i).1 = (occupantFragment n).weight x (m.2.1 i)) ∧
      (∀ i, 0 ≤ W (m.2.1 i).1) ∧ ∑ i, W (m.2.1 i).1 = 1 := by
  have all (i : Fin m.1) : W (m.2.1 i).1 = state x.1 (m.2.1 i).1 :=
    (criterion hn h x).mp dark _
  refine ⟨all,fun i => (all i).symm ▸ (measured x m).1 i,?_⟩
  exact (Finset.sum_congr rfl fun i _ => all i).trans (measured x m).2

end Seeker.Odds313
