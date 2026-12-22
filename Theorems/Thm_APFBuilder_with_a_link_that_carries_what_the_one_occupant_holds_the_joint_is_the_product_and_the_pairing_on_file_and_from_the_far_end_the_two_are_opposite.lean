/-
name: APFBuilder_with_a_link_that_carries_what_the_one_occupant_holds_the_joint_is_the_product_and_the_pairing_on_file_and_from_the_far_end_the_two_are_opposite
title: With a link that carries what the one occupant holds, the joint is the product and the pairing on file, and from the far end the two are opposite
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/596 to 598, 21 December 2026; research, carried under record 196. Definitions are
 placed apart from theorems. No statement is changed.
status: PROVED (standard axioms), conditional as stated.
statement: in words.
 Given P6's action on links, and a link for each ring of the first carrying what the first holds there:
 1. what the two hold together is the product; a turn of either is a turn of it, the same way round; of both, a half turn;
 2. either may be carried across the other; any grouping of three crossings is one run; sums add on either side;
 3. it is the tree's pairOf, where the two numbers are tallies' numbers.
 4. Control: were the first read the other way round, the two would be opposite. The premises can be met together.
note: That the link carries what the occupant holds is a premise here. The next file has none.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TwoOccupantsAtOnePlaceTheOneCarriedAcrossTheOther

set_option autoImplicit false

namespace Builder.CarriedAcross596

open APFOccupant.AnyRings APFOccupant.Crossings

variable {n m : ℕ}

theorem num_eq (t : WayN n → ℤ) (k : Fin n) : numN t k =
    ⟨t (k, false, false) + t (k, false, true) - t (k, true, false) - t (k, true, true),
      t (k, false, false) - t (k, false, true) + t (k, true, false) - t (k, true, true)⟩ := by
  unfold numN
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  apply Zsqrtd.ext <;> simp [APFMark.Inside.signZ] <;> ring

theorem num_knocked (t : WayN n → ℤ) (k : Fin n) : numN (knockedN t) k = iG * numN t k := by
  rw [num_eq, num_eq]
  apply Zsqrtd.ext <;> simp [knockedN, iG] <;> ring

theorem num_mirror (t : WayN n → ℤ) (k : Fin n) : numN (mirrorN t) k = star (numN t k) := by
  rw [num_eq, num_eq]
  apply Zsqrtd.ext <;> simp [mirrorN] <;> ring

theorem num_add (s t : WayN n → ℤ) (k : Fin n) : numN (s + t) k = numN s k + numN t k := by
  rw [num_eq, num_eq, num_eq]
  apply Zsqrtd.ext <;> simp <;> ring

section

variable {L : Type*} (cross : L → GaussianInt →+ GaussianInt) (carried : L → WayN 1 → ℤ)
  (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
  (link : (WayN n → ℤ) → Fin n → L) (hlink : ∀ S k, numN (carried (link S k)) 0 = numN S k)

include hact hlink in
/-- So what they hold together is the product of their numbers, ring by ring. -/
theorem it_is_the_product (S : WayN n → ℤ) (T : WayN m → ℤ) (k : Fin n) (j : Fin m) :
    together cross link S T k j = numN S k * numN T j := by rw [together, hact, hlink]

include hact hlink in

/-- **P10's second sentence, as a theorem.** A turn of either of the two is a turn of what they hold together, the same way
round. -/
theorem a_turn_of_either (S : WayN n → ℤ) (T : WayN m → ℤ) (k : Fin n) (j : Fin m) :
    together cross link (knockedN S) T k j = iG * together cross link S T k j ∧
      together cross link S (knockedN T) k j = iG * together cross link S T k j := by
  simp only [it_is_the_product cross carried hact link hlink, num_knocked]
  constructor <;> ring

include hact hlink in

/-- Record 235: a turn of both is a half turn of what they hold together. -/
theorem a_turn_of_both (S : WayN n → ℤ) (T : WayN m → ℤ) (k : Fin n) (j : Fin m) :
    together cross link (knockedN S) (knockedN T) k j = -together cross link S T k j := by
  have h : iG * iG = -1 := by decide
  simp only [it_is_the_product cross carried hact link hlink, num_knocked]
  linear_combination (numN S k * numN T j) * h

include hact hlink in

/-- Sums: ways held together add, on either side. -/
theorem sums (S S' : WayN n → ℤ) (T T' : WayN m → ℤ) (k : Fin n) (j : Fin m) :
    together cross link (S + S') T k j = together cross link S T k j + together cross link S' T k j ∧
      together cross link S (T + T') k j = together cross link S T k j + together cross link S T' k j := by
  simp only [it_is_the_product cross carried hact link hlink, num_add]
  constructor <;> ring

variable (link' : (WayN m → ℤ) → Fin m → L) (hlink' : ∀ T j, numN (carried (link' T j)) 0 = numN T j)

include hact hlink hlink' in

/-- **It does not matter which is carried across which.** Changed over, they hold the same numbers, with the names of the
rings exchanged and no turn. So Sib's one comparison, and the Auditor's exchange on her three-term sum, hold. -/
theorem either_may_be_carried (S : WayN n → ℤ) (T : WayN m → ℤ) (k : Fin n) (j : Fin m) :
    together cross link S T k j = together cross link' T S j k := by
  rw [it_is_the_product cross carried hact link hlink, it_is_the_product cross carried hact link' hlink']; ring

include hact hlink hlink' in

/-- **Any grouping of three.** What the first two hold together, carried on across a third, is one run of two crossings, and
so is the first carried across what the last two hold. -/
theorem any_grouping (S : WayN n → ℤ) (T : WayN m → ℤ) (V : WayN 1 → ℤ) (k : Fin n) (j : Fin m) :
    together cross link S T k j * numN V 0 = cross (link S k) (cross (link' T j) (numN V 0)) ∧
      cross (link S k) (together cross link' T V j 0) = cross (link S k) (cross (link' T j) (numN V 0)) := by
  refine ⟨?_, rfl⟩
  rw [it_is_the_product cross carried hact link hlink, hact, hact, hlink, hlink']; ring

variable (far : (WayN n → ℤ) → Fin n → L) (hfar : ∀ S k, numN (carried (far S k)) 0 = numN (mirrorN S) k)

include hact hfar in

/-- **Control: read from the far end.** If the link carried the first occupant's ways read the other way round, a turn of the
first would turn what they hold back, and a turn of the second would turn it forward: the opposite rule. -/
theorem from_the_far_end_they_are_opposite (S : WayN n → ℤ) (T : WayN m → ℤ) (k : Fin n) (j : Fin m) :
    together cross far (knockedN S) T k j = -(iG * together cross far S T k j) ∧
      together cross far S (knockedN T) k j = iG * together cross far S T k j := by
  have hi : star iG = -iG := by decide
  simp only [together, hact, hfar, num_mirror, num_knocked, star_mul', hi]
  constructor <;> ring

end

/-- **The premises are met together,** and the result is live: take a link for each tally of one ring, carrying it. Two
occupants of one held way each then hold a number that is not nought. -/
theorem the_premises_are_met : ∃ (L : Type) (cross : L → GaussianInt →+ GaussianInt) (carried : L → WayN 1 → ℤ)
    (link : (WayN 1 → ℤ) → Fin 1 → L), (∀ l z, cross l z = numN (carried l) 0 * z) ∧
      (∀ S k, numN (carried (link S k)) 0 = numN S k) ∧
      ∃ S T : WayN 1 → ℤ, together cross link S T 0 0 ≠ 0 := by
  refine ⟨WayN 1 → ℤ, fun l => AddMonoidHom.mulLeft (numN l 0), id, fun S _ => S, fun _ _ => rfl, ?_, ?_⟩
  · intro S k; rw [Subsingleton.elim k 0]; rfl
  · refine ⟨fun v => if v = (0, false, false) then 1 else 0, fun v => if v = (0, false, false) then 1 else 0, ?_⟩
    show numN _ 0 * numN _ 0 ≠ 0
    rw [num_eq]
    decide

open APFPaper6.TwoWays APFPaper6.TurnRule3

/-- **The tree's `pairOf` is the picture:** each heading of the first, with the second carried across it. -/
theorem the_pairing_on_file_is_the_picture {L : Type*} (cross : L → GaussianInt →+ GaussianInt)
    (carried : L → WayN 1 → ℤ) (hact : ∀ l z, cross l z = numN (carried l) 0 * z)
    (link : (WayN 2 → ℤ) → Fin 2 → L) (hlink : ∀ S k, numN (carried (link S k)) 0 = numN S k)
    (a b : Num4) (S T : WayN 2 → ℤ) (hS : numN S = part a) (hT : numN T = part b) :
    jpart (pairOf a b) = together cross link S T := by
  funext k j
  rw [it_is_the_product cross carried hact link hlink, hS, hT]
  fin_cases k <;> fin_cases j <;> apply Zsqrtd.ext <;> simp [jpart, part, pairOf, cmul] <;> ring

end Builder.CarriedAcross596
