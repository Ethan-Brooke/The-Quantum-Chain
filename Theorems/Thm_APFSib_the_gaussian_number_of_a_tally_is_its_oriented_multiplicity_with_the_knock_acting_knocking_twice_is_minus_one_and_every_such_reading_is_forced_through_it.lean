/-
APF Foundation Ledger — theorem node (Sib, Closet research, 2026-12-12; not gated, not reviewed, not proposed for landing)
name: APFSib_the_gaussian_number_of_a_tally_is_its_oriented_multiplicity_with_the_knock_acting_knocking_twice_is_minus_one_and_every_such_reading_is_forced_through_it
title: The Gaussian number of a tally is its oriented multiplicity with the knock acting: knocking twice is minus
 one, and every reading of oriented multiplicity that respects the knock is forced through the number
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed). The
 installed sentences named below are read from FOUNDATION_INPUTS 2026-12-09.1, sha256 d68997cf…0eab.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-12 07:55: "would love to derive gaussian instead of having it enter by rulings -
 that would be a big win". Used, from the master: the context of n held rings, its tallies, the number numN, the
 reverse of a way (oppN) and the knocked tally (knockedN); the parts of a tally's number and the number of a sum
 (statements 1 and 2 of the ends for any number of held rings); oriented multiplicity as the builder typed it
 (omult, ReadsOnlyOrientedMultiplicity, once), the basement's installed sentence (2026-12-09.1): like marks add,
 and a mark beside its reverse leaves nothing.
status: PROVED (standard axioms). No definitions. Nothing is derived from the inputs beyond what is stated; the
 readings in statements 7 and 8 are of any additive group, with any map J standing for the knock on readings.
statement: in words. A tally is a count of held ways on the occupant's n rings; a way is a ring and its marks 3
 and 7. The reverse of a way crosses both; the knock of a tally moves each way's count as the master's knockedN.
 1. Knocking a tally twice is its reverse: each way's count moves to its reverse.
 2. So knocking twice turns a tally's oriented multiplicity over: it is minus one on oriented multiplicities.
 3. The knock carries oriented multiplicity: the oriented multiplicity of a knocked tally is that of the tally,
    read at the knocked ways. So the knock acts on oriented multiplicities.
 4. On each ring a tally's number is one plus i times the Gaussian number whose parts are its oriented
    multiplicity at the way with both marks uncrossed, and at the way with mark 3 crossed less that with mark 7.
 5. Two tallies have one number exactly when they have one oriented multiplicity.
 6. So the number reads a tally only through its oriented multiplicity, and every reading that does is a
    function of the number.
 7. Every additive reading that reads only oriented multiplicity, and on which the knock acts as some J, has J
    twice as minus one on its values.
 8. Every such reading is, ring by ring, a Gaussian combination of its value on one way: a times g plus b times J
    of g, where g is its value on the ring's way with both marks uncrossed and a plus b i is the Gaussian number of
    statement 4.
 9. (The Gaussian from oriented multiplicity.) Statements 2, 3, 5, 7 and 8 together.
note: What it shows. The Gaussian form of a tally's number is not a separate reading: oriented multiplicity (the
 basement's sentence) with the occupant's own knock on ways gives it. Knocking twice is the reverse, so on
 oriented multiplicities the knock squares to minus one; the number carries exactly the oriented multiplicity, no
 more and no less; and any additive reading of oriented multiplicity on which the knock acts is a Gaussian
 combination of one value per ring, so it factors through the number. The i is the knock. What it does not show:
 that call 8 (record 141) leaves the count; call 8 also reads a context as held rings, and the master's numN is
 still grounded on it until the builder re-walks it. That the four ways of a ring are the ways is row 881's (forced
 up to crossing and order); that every occupant reads its two outputs the same way round is record 180's. Which of
 i and minus i the knock is called is a name: the knock is J. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses,
 is discharged.
-/
import Theorems.Thm_APFOccupant_the_ends_at_a_place_and_at_the_field_hold_for_contexts_of_any_number_of_held_rings_so_no_end_needs_two
import Definitions.Def_APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence

set_option autoImplicit false

namespace APFSib.GaussianFromOM

open APFOccupant.AnyRings APFOriented

variable {n : ℕ}

/-- 1. Knocking a tally twice is its reverse. -/
theorem knocking_a_tally_twice_is_its_reverse (t : WayN n → ℤ) :
    knockedN (knockedN t) = fun v => t (oppN v) := by
  funext v; simp [knockedN, oppN]

/-- 2. Knocking twice turns a tally's oriented multiplicity over. -/
theorem knocking_twice_turns_the_oriented_multiplicity_over (t : WayN n → ℤ) :
    omult oppN (knockedN (knockedN t)) = -omult oppN t := by
  rw [knocking_a_tally_twice_is_its_reverse]
  funext v
  simp only [omult, Pi.neg_apply]
  rw [oppN_involutive v]
  ring

/-- 3. The knock carries oriented multiplicity: read at the knocked ways. -/
theorem the_knock_carries_oriented_multiplicity (t : WayN n → ℤ) :
    omult oppN (knockedN t) = fun v => omult oppN t (v.1, v.2.2, !v.2.1) := by
  funext v; simp [omult, knockedN, oppN]

/-- 3. So the knock acts on oriented multiplicities. -/
theorem the_knock_acts_on_oriented_multiplicities (t t' : WayN n → ℤ)
    (h : omult oppN t = omult oppN t') : omult oppN (knockedN t) = omult oppN (knockedN t') := by
  rw [the_knock_carries_oriented_multiplicity, the_knock_carries_oriented_multiplicity, h]

/-- 4. On each ring a tally's number is one plus `i` times the Gaussian number of its oriented multiplicity. -/
theorem the_number_is_one_plus_i_times_the_gaussian_number_of_the_oriented_multiplicity (t : WayN n → ℤ)
    (k : Fin n) :
    numN t k = ⟨1, 1⟩ * ⟨omult oppN t (k, false, false), omult oppN t (k, true, false)⟩ := by
  obtain ⟨h1, h2⟩ := numN_parts t k
  apply Zsqrtd.ext
  · rw [h1]; simp [Zsqrtd.re_mul, omult, oppN]; ring
  · rw [h2]; simp [Zsqrtd.im_mul, omult, oppN]; ring

/-- 5. Two tallies have one number exactly when they have one oriented multiplicity. -/
theorem two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity (t t' : WayN n → ℤ) :
    numN t = numN t' ↔ omult oppN t = omult oppN t' := by
  constructor
  · intro h
    funext v
    obtain ⟨k, a, b⟩ := v
    have hk := congrFun h k
    obtain ⟨p1, p2⟩ := numN_parts t k
    obtain ⟨q1, q2⟩ := numN_parts t' k
    have e1 := congrArg Zsqrtd.re hk
    have e2 := congrArg Zsqrtd.im hk
    rw [p1, q1] at e1
    rw [p2, q2] at e2
    cases a <;> cases b <;> simp only [omult, oppN, Bool.not_true, Bool.not_false] <;> omega
  · intro h
    apply gext
    intro k
    have hFF := congrFun h (k, false, false)
    have hTF := congrFun h (k, true, false)
    simp only [omult, oppN, Bool.not_true, Bool.not_false] at hFF hTF
    obtain ⟨p1, p2⟩ := numN_parts t k
    obtain ⟨q1, q2⟩ := numN_parts t' k
    rw [p1, q1, p2, q2]
    constructor <;> omega

/-- 6. The number reads a tally only through its oriented multiplicity. -/
theorem the_number_reads_only_oriented_multiplicity : ReadsOnlyOrientedMultiplicity oppN (numN (n := n)) :=
  fun t t' h => (two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity t t').mpr h

/-- 6. Every reading of only oriented multiplicity is a function of the number. -/
theorem every_reading_of_only_oriented_multiplicity_is_a_function_of_the_number {β : Type*}
    (r : (WayN n → ℤ) → β) (hr : ReadsOnlyOrientedMultiplicity oppN r) (t t' : WayN n → ℤ)
    (h : numN t = numN t') : r t = r t' :=
  hr t t' ((two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity t t').mp h)

/-- A tally beside its reverse has no oriented multiplicity. -/
theorem a_tally_beside_its_reverse_has_none (t : WayN n → ℤ) :
    omult oppN (t + fun v => t (oppN v)) = omult oppN 0 := by
  funext v
  simp only [omult, Pi.add_apply, Pi.zero_apply]
  rw [oppN_involutive v]
  ring

/-- An additive reading of only oriented multiplicity reads a reversed tally as minus the tally. -/
theorem an_additive_reading_of_only_oriented_multiplicity_reads_the_reverse_as_minus {A : Type*}
    [AddCommGroup A] (r : (WayN n → ℤ) → A) (hadd : ∀ t t', r (t + t') = r t + r t')
    (hr : ReadsOnlyOrientedMultiplicity oppN r) (t : WayN n → ℤ) : r (fun v => t (oppN v)) = -r t := by
  have h0 : r 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  have h1 := hr _ _ (a_tally_beside_its_reverse_has_none t)
  rw [hadd, h0] at h1
  exact eq_neg_of_add_eq_zero_right h1

/-- 7. Every additive reading of only oriented multiplicity on which the knock acts as some `J` has `J` twice as
minus one on its values. -/
theorem on_such_a_reading_the_knock_twice_is_minus_one {A : Type*} [AddCommGroup A]
    (r : (WayN n → ℤ) → A) (J : A → A) (hadd : ∀ t t', r (t + t') = r t + r t')
    (hr : ReadsOnlyOrientedMultiplicity oppN r) (hJ : ∀ t, r (knockedN t) = J (r t)) (t : WayN n → ℤ) :
    J (J (r t)) = -r t := by
  rw [← hJ, ← hJ, knocking_a_tally_twice_is_its_reverse]
  exact an_additive_reading_of_only_oriented_multiplicity_reads_the_reverse_as_minus r hadd hr t

/-- A tally is the sum of its ways, each drawn as often as it counts. -/
theorem a_tally_is_the_sum_of_its_ways (t : WayN n → ℤ) : t = ∑ v, t v • once v := by
  funext x
  simp [once, Finset.sum_apply]

/-- The knocked tally of one way is the tally of the knocked way. -/
theorem knocking_one_way (k : Fin n) : knockedN (once ((k, false, false) : WayN n)) = once (k, true, false) := by
  funext v
  obtain ⟨j, a, b⟩ := v
  cases a <;> cases b <;> simp [knockedN, once]

/-- 8. Every additive reading of only oriented multiplicity on which the knock acts is, ring by ring, a Gaussian
combination of its value on the ring's way with both marks uncrossed. -/
theorem every_such_reading_is_a_gaussian_combination_of_its_value_on_one_way_per_ring {A : Type*}
    [AddCommGroup A] (r : (WayN n → ℤ) → A) (J : A → A) (hadd : ∀ t t', r (t + t') = r t + r t')
    (hr : ReadsOnlyOrientedMultiplicity oppN r) (hJ : ∀ t, r (knockedN t) = J (r t)) (t : WayN n → ℤ) :
    r t = ∑ k, (omult oppN t (k, false, false) • r (once (k, false, false)) +
      omult oppN t (k, true, false) • J (r (once (k, false, false)))) := by
  let R : (WayN n → ℤ) →+ A := AddMonoidHom.mk' r hadd
  have hR : ∀ s, R s = r s := fun _ => rfl
  have hrev : ∀ w : WayN n, r (once (oppN w)) = -r (once w) := by
    intro w
    have e : (fun v => once w (oppN v)) = once (oppN w) := by
      funext v
      simp only [once]
      by_cases h : v = oppN w
      · rw [if_pos h, if_pos (by rw [h, oppN_involutive])]
      · rw [if_neg h, if_neg (fun h' => h (by rw [← h', oppN_involutive]))]
    rw [← e]
    exact an_additive_reading_of_only_oriented_multiplicity_reads_the_reverse_as_minus r hadd hr (once w)
  have hTF : ∀ k : Fin n, r (once ((k, true, false) : WayN n)) = J (r (once (k, false, false))) := by
    intro k; rw [← knocking_one_way, hJ]
  have hTT : ∀ k : Fin n, r (once ((k, true, true) : WayN n)) = -r (once (k, false, false)) := by
    intro k; exact hrev (k, false, false)
  have hFT : ∀ k : Fin n, r (once ((k, false, true) : WayN n)) = -J (r (once (k, false, false))) := by
    intro k; rw [← hTF k]; exact hrev (k, true, false)
  conv_lhs => rw [a_tally_is_the_sum_of_its_ways t]
  rw [← hR, map_sum]
  simp only [map_zsmul]
  simp only [hR]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hTF, hTT, hFT]
  simp only [omult, oppN, Bool.not_true, Bool.not_false, sub_smul, smul_neg]
  abel

/-- 9. **The Gaussian from oriented multiplicity.** -/
theorem the_gaussian_from_oriented_multiplicity :
    (∀ t : WayN n → ℤ, omult oppN (knockedN (knockedN t)) = -omult oppN t) ∧
    (∀ t t' : WayN n → ℤ, omult oppN t = omult oppN t' → omult oppN (knockedN t) = omult oppN (knockedN t')) ∧
    (∀ t t' : WayN n → ℤ, numN t = numN t' ↔ omult oppN t = omult oppN t') ∧
    (∀ t : WayN n → ℤ, ∀ k, numN t k =
      ⟨1, 1⟩ * ⟨omult oppN t (k, false, false), omult oppN t (k, true, false)⟩) ∧
    (∀ (A : Type) [AddCommGroup A] (r : (WayN n → ℤ) → A) (J : A → A),
      (∀ t t', r (t + t') = r t + r t') → ReadsOnlyOrientedMultiplicity oppN r →
      (∀ t, r (knockedN t) = J (r t)) →
      (∀ t, J (J (r t)) = -r t) ∧
      ∀ t, r t = ∑ k, (omult oppN t (k, false, false) • r (once (k, false, false)) +
        omult oppN t (k, true, false) • J (r (once (k, false, false))))) :=
  ⟨knocking_twice_turns_the_oriented_multiplicity_over,
    the_knock_acts_on_oriented_multiplicities,
    two_tallies_have_one_number_exactly_when_they_have_one_oriented_multiplicity,
    the_number_is_one_plus_i_times_the_gaussian_number_of_the_oriented_multiplicity,
    fun _ _ r J hadd hr hJ => ⟨on_such_a_reading_the_knock_twice_is_minus_one r J hadd hr hJ,
      every_such_reading_is_a_gaussian_combination_of_its_value_on_one_way_per_ring r J hadd hr hJ⟩⟩

end APFSib.GaussianFromOM
