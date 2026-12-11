/-
APF Foundation Ledger — theorem node DRAFT (Sib, side pass 11, 2026-12-09; carried into the master tree by the builder,
 2026-12-09 16:02; not gated, not reviewed). The code below this header is hers, unchanged but for its definitions,
 moved to Def_APFOccupant_TwoOneRingOccupantsAtAJointTheirNumbersJoinedOverTheWholeNumbersEachOccupantsKnockAndTheOneIRecords.
name: APFOccupant_two_occupants_at_a_joint_built_over_whole_numbers_carry_two_knocks_where_the_knock_is_the_same_knock_at_the_joint_one_gaussian_number_remains
title: Two one-ring occupants at a joint, their numbers joined over the whole numbers: each occupant's knock acts, the
 two knocks commute and each squares to minus one, yet they differ; where the knock is the same knock at the joint,
 exactly one Gaussian number remains, on which the knock is times i; where they are opposite, a second
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Sib's side pass 11, theorem file sha256 253da79803f18de0eb3e772c65b75a7012615f9926e9d1f200f32c0f7d615038. Carried on
 the author to this seat, 2026-12-09 15:55 Pacific: "yes and yes" (record 144, and this seat's part of Auditor 023,
 the four-component joint test, for which Sib asks these files carried: MSG sib 286 section 3).
status: PROVED.
statement: in words (Sib's). 1. Each knock done twice is minus; the two knocks commute. 2. The two knocks are not the
 same. 3. (One i.) The joint records on which A's knock and B's knock agree are exactly (a, b, b, -a): one Gaussian
 number a + bi. On them the knock is times i. 4. (The other i.) Those on which they are opposite are exactly
 (a, b, -b, a). 5. Every joint record is the sum of one of each, after doubling: 2x = (one i) + (the other i).
note: KEEP WITH IT (Auditor 022). The agreeing records of 3 are one Gaussian number, but they are not yet the balanced
 joint with the original pair map: the integer fold (a - d) + (b + c)i reads twice on them (oneI z to 2z) and once on
 the raw unit 1x1. The factor of two is not removed by any division here (statement 5 keeps it visible; the
 rank-four fold is the builder's row of pass 495).
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TwoOneRingOccupantsAtAJointTheirNumbersJoinedOverTheWholeNumbersEachOccupantsKnockAndTheOneIRecords

set_option autoImplicit false

namespace APFOccupant.TwoOccupants

/-- **1. Each knock twice is minus, and the two commute.** -/
theorem knocks_square_to_minus_and_commute (x : Joint) :
    knockA (knockA x) = neg x ∧ knockB (knockB x) = neg x ∧ knockA (knockB x) = knockB (knockA x) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [knockA, knockB, neg]

/-- **2. The two knocks are not the same.** -/
theorem the_knocks_differ : knockA ≠ knockB := by
  intro h
  have := congrArg Joint.c (congrFun h ⟨1, 0, 0, 0⟩)
  simp [knockA, knockB] at this

/-- **3. One i: where the two knocks agree, the record is (a, b, b, -a), one Gaussian number, and the knock is times i on it.** -/
theorem where_the_knocks_agree (x : Joint) : knockA x = knockB x ↔ x.c = x.b ∧ x.d = -x.a := by
  constructor
  · intro h
    have h1 := congrArg Joint.a h; have h2 := congrArg Joint.b h
    simp [knockA, knockB] at h1 h2
    exact ⟨h1.symm, by linarith⟩
  · rintro ⟨hc, hd⟩
    ext <;> simp [knockA, knockB, hc, hd]

theorem oneI_agrees (z : GaussianInt) : knockA (oneI z) = knockB (oneI z) :=
  (where_the_knocks_agree _).2 ⟨rfl, rfl⟩

theorem on_one_i_the_knock_is_times_i (z : GaussianInt) : knockA (oneI z) = oneI (⟨0, 1⟩ * z) := by
  ext <;> simp [knockA, oneI]

theorem every_agreeing_record_is_one_gaussian_number (x : Joint) (h : knockA x = knockB x) :
    x = oneI ⟨x.a, x.b⟩ := by
  obtain ⟨hc, hd⟩ := (where_the_knocks_agree x).1 h
  ext <;> simp [oneI, hc, hd]

/-- **4. The other i: where the knocks are opposite, the record is (a, b, -b, a).** -/
theorem where_the_knocks_are_opposite (x : Joint) : knockA x = neg (knockB x) ↔ x.c = -x.b ∧ x.d = x.a := by
  constructor
  · intro h
    have h1 := congrArg Joint.a h; have h2 := congrArg Joint.b h
    simp [knockA, knockB, neg] at h1 h2
    exact ⟨by linarith, h2.symm⟩
  · rintro ⟨hc, hd⟩
    ext <;> simp [knockA, knockB, neg, hc, hd]

/-- **5. Twice any record is a one-i record plus an other-i record.** -/
theorem twice_every_record_splits (x : Joint) :
    ∃ y z : Joint, knockA y = knockB y ∧ knockA z = neg (knockB z) ∧
      (⟨2 * x.a, 2 * x.b, 2 * x.c, 2 * x.d⟩ : Joint) = ⟨y.a + z.a, y.b + z.b, y.c + z.c, y.d + z.d⟩ := by
  refine ⟨⟨x.a - x.d, x.b + x.c, x.b + x.c, x.d - x.a⟩, ⟨x.a + x.d, x.b - x.c, x.c - x.b, x.a + x.d⟩, ?_, ?_, ?_⟩
  · exact (where_the_knocks_agree _).2 ⟨rfl, by ring⟩
  · exact (where_the_knocks_are_opposite _).2 ⟨by ring, rfl⟩
  · ext <;> simp <;> ring

end APFOccupant.TwoOccupants
