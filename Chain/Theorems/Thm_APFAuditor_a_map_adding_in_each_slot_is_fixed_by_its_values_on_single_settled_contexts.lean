/-
name: APFAuditor_a_map_adding_in_each_slot_is_fixed_by_its_values_on_single_settled_contexts
title: A map that adds in each slot is fixed by its values on single settled contexts
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 259 and 260, Closet branch auditor/260-b91513ac, 21 December 2026; private research, carried under
 record 196. Definitions are placed apart from theorems and imports pointed at the rows. No statement is changed.
status: PROVED (standard axioms).
statement: in words.
 1. A settled ring and its first and third knocks differ by 2 and by 2i on that ring, and by nothing elsewhere.
 2. So two maps that add, and agree on single contexts of held rings, agree on all numbers; and so in both slots.
note: A tally's two parts are both even or both odd, so not every pair of numbers is a tally's. This closes that gap without supposing a tally for each.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_ALawOfPairsThatAddsInEachSlotAndAgreesOnSettledRings
import Theorems.Thm_APFAuditor_any_link_showing_the_same_ordered_marks_gives_the_same_pairing_and_a_mirrored_transfer_fails_the_sum_of_three_pairs

set_option autoImplicit false

namespace Auditor260

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259

variable {n m : ℕ}

theorem flipOne (b : Bool) :
    let s := if b then knock (knock (knock base)) else knock base
    held s ∧ reading [fun _ : Fin 1 => base] 0 - reading [fun _ : Fin 1 => s] 0 =
       (2 : G) * (if b then quarter else 1) := by
  have hw : held (knock base) := by unfold held; decide
  have hz : held (knock (knock (knock base))) := by unfold held; decide
  have hz' : reading [fun _ : Fin 1 => knock (knock (knock base))] 0 = ⟨1,-1⟩ := by
    unfold reading
    apply Zsqrtd.ext
    · rw [(numN_parts _ _).1]; decide
    · rw [(numN_parts _ _).2]; decide
  cases b
  · exact ⟨hw,by
      change reading A 0 - reading D 0 = (2 : G) * 1
      rw [originalCuts.2.2.1,originalCuts.2.2.2]; decide⟩
  · exact ⟨hz,by
      change reading A 0 - reading [fun _ : Fin 1 => knock (knock (knock base))] 0 = 2 * quarter
      rw [originalCuts.2.2.1,hz']; decide⟩

theorem isolate (k : Fin n) (b : Bool) :
    ∃ s t : CtxN n, (∀ j, held (s j)) ∧ (∀ j, held (t j)) ∧
      reading [s] - reading [t] = axis k (if b then quarter else 1) +
        axis k (if b then quarter else 1) := by
  let r := if b then knock (knock (knock base)) else knock base
  have h0 : held base := by unfold held; decide
  have hr : held r := (flipOne b).1
  refine ⟨fun _ => base,vary k r,fun _ => h0,?_,?_⟩
  · intro j
    unfold vary
    split <;> assumption
  · funext j
    rw [Pi.sub_apply,Pi.add_apply, ← ownNumber [fun _ => base] j, ← ownNumber [vary k r] j]
    by_cases e : j = k
    · simp only [atRing,List.map_cons,List.map_nil,vary,axis,if_pos e]
      rw [← two_mul]
      exact (flipOne b).2
    · simp [atRing,vary,axis,e]

theorem determined (f g : (Fin n → G) →+ G)
    (h : ∀ c : CtxN n, (∀ k, held (c k)) → f (reading [c]) = g (reading [c])) :
    ∀ u, f u = g u := by
  have basis (k : Fin n) (b : Bool) :
      f (axis k (if b then quarter else 1)) = g (axis k (if b then quarter else 1)) := by
    obtain ⟨s,t,hs,ht,e⟩ := isolate k b
    have w : f (reading [s]-reading [t]) = g (reading [s]-reading [t]) := by
      rw [map_sub,map_sub,h s hs,h t ht]
    rw [e,map_add,map_add,← two_mul,← two_mul] at w
    exact mul_left_cancel₀ (by decide : (2 : G) ≠ 0) w
  have any (k : Fin n) (z : G) : f (axis k z) = g (axis k z) := by
    have split : axis k z = z.re • axis k 1 + z.im • axis k quarter := by
      funext j
      by_cases e : j = k
      · simp only [Pi.add_apply,Pi.smul_apply,axis,if_pos e]
        apply Zsqrtd.ext <;> simp [quarter]
      · simp [axis,e]
    have er : f (axis k 1) = g (axis k 1) := basis k false
    have ei : f (axis k quarter) = g (axis k quarter) := basis k true
    rw [split,map_add,map_add,map_zsmul,map_zsmul,map_zsmul,map_zsmul,er,ei]
  intro u
  have hu : u = ∑ k, axis k (u k) := by
    funext j
    simp [Finset.sum_apply,axis]
  rw [hu,map_sum,map_sum]
  exact Finset.sum_congr rfl fun k _ => any k _

/-- Only n-ring and m-ring settled singleton inputs are compared. No
    pointwise locality of F or independent choice of one link per tally. -/
theorem determinedPair (f g : (Fin n → G) →+ (Fin m → G) →+ G)
    (h : ∀ (c : CtxN n) (d : CtxN m), (∀ k, held (c k)) → (∀ j, held (d j)) →
      f (reading [c]) (reading [d]) = g (reading [c]) (reading [d])) :
    ∀ u v, f u v = g u v := by
  intro u v
  apply determined (f.flip v) (g.flip v) _ u
  intro c hc
  exact determined (f (reading [c])) (g (reading [c])) (fun d hd => h c d hc hd) v

end Auditor260
