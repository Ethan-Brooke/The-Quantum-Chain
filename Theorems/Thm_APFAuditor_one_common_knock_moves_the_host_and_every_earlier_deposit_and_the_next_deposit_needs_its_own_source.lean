/-
name: APFAuditor_one_common_knock_moves_the_host_and_every_earlier_deposit_and_the_next_deposit_needs_its_own_source
title: One common knock moves the host and every earlier deposit, and the next deposit needs its own source
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor (266), Closet branch auditor/266-ad076418, 21 December 2026; research, carried
 under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Put the host first in the list and all earlier contributions after it. One step is one common knock of the whole list, with the
    new contribution set at its end.
 2. With an offer that reads other than nought, only one knock for the earlier contribution gives the second total, of 0, 1, 2, 3.
 3. After n encounters the list has 1 + n m entries, m those of the offer. Knocks keep the length. So no run of common knocks
    gives the next list.
note: On Sib's strip and Auditor 264's question. Entries count occurrences, and carry no price. The two contacts are cuts of the arithmetic and not an original trial. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheHostWithEveryEarlierDepositInOneList
import Theorems.Thm_APFSib_one_step_of_the_first_takes_its_own_two_marks_and_what_the_second_has_left_on_its_strip_by_the_same_round_while_the_second_stays
import Definitions.Def_APFSib_TheTwoSidesOfADrawingOnAStrip

set_option autoImplicit false

namespace Auditor266

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259 Auditor262 APFOne.TheFamilyOnTheRing

open APFSib.OwnStep APFSib.SecondStays APFSib.StandsIn APFSib.OnTheFirstsStrip

/-- One literal map over all old entries, followed by the new contribution. -/
theorem one_map (c : CtxN 1) (s : FamilyN 1) (n : ℕ) :
    together c s (n+1) = advance (together c s n) ++ deposit c s n := by
  have e : at_ (n+1) c = knockCtx (at_ n c) := Function.iterate_succ_apply' _ _ _
  unfold together
  rw [e, inside]
  rfl

theorem common_round (c : CtxN 1) (hc : ∀ k, held (c k)) {s : FamilyN 1} (hs : settled s) (n : ℕ) :
    settled (together c s n) ∧ sides (together c s (n+1)) =
      APFOccupant.StripForm.round (sides (together c s n)) + sides (deposit c s n) := by
  have h : settled (together c s n) := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | g
    · exact at_held c hc n
    · exact inside_is_held c hs n d g
  exact ⟨h, by rw [one_map, sides_add, a_knock_is_the_round h]⟩

theorem counted (c : CtxN 1) (s : FamilyN 1) (n : ℕ) :
    (together c s n).length = n * s.length + 1 := by
  induction n with
  | zero => simp [together, inside]
  | succ n ih =>
    have l : (deposit c s n).length = s.length := by
      unfold deposit arm
      split <;> simp [advance]
    rw [one_map, List.length_append, l, show (advance (together c s n)).length =
        (together c s n).length from List.length_map knockCtx, ih, Nat.succ_mul]
    omega

/-- A mere iteration of the common knock cannot also supply the new list entries. -/
theorem offer_needed (c : CtxN 1) (s : FamilyN 1) (hs : s ≠ []) (n k : ℕ) :
    stepped k (together c s n) ≠ together c s (n+1) := by
  have l : (stepped k (together c s n)).length = (together c s n).length := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show stepped (k+1) (together c s n) = advance (stepped k (together c s n)) from
        Function.iterate_succ_apply' _ _ _, advance, List.length_map, ih]
  intro e
  rw [e, counted, counted, Nat.succ_mul] at l
  have hh : 0 < s.length := List.length_pos_iff.mpr hs
  omega

/-- Compare the earlier deposit's transport at encounter two. The host and the new
    contribution are identical in both tallies. A nonzero offer is essential. -/
theorem two_contacts (c : CtxN 1) {s : FamilyN 1} (hs : settled s) (hn : reading s 0 ≠ 0) (v : ℕ) :
    reading (together c s 2) 0 =
      reading ([at_ 2 c] ++ (stepped v (deposit c s 0) ++ deposit c s 1)) 0 ↔
    quarter ^ v = quarter := by
  have h : settled (deposit c s 0) := (signedArm _ hs).1
  have nz : reading (deposit c s 0) 0 ≠ 0 := by
    unfold deposit
    rw [(signedArm _ hs).2]
    exact mul_ne_zero (by unfold sign; split <;> decide) hn
  have e : together c s 2 = [at_ 2 c] ++ (stepped 1 (deposit c s 0) ++ deposit c s 1) := rfl
  rw [e, add, add, add, add, (stepped_number 1 h).2, (stepped_number v h).2, pow_one,
    add_right_inj, add_left_inj]
  exact ⟨fun a => (mul_right_cancel₀ nz a).symm, fun a => by rw [a]⟩

end Auditor266
