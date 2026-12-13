/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_the_tally_statements_for_original_field_and_joint_readings
title: Tally in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, Tally141.lean and its original source and build records.
statement: Exact integral version of the ratio criterion. Both scaling factors used in the proof belong to the original number ring.
-/
import Definitions.Def_APFSeeker_TheTallyForOriginalFieldAndJointReadings

set_option autoImplicit false

namespace Seeker.Tally141

open APFOccupant.AnyRings APFOccupant.StripForm Seeker.Ratio141

theorem formOnTally {n : ℕ} (t : WayN n → ℤ) (k : Fin n) :
    components (numN (knockedN t) k) = round (components (numN t k)) := by
  rw [a_knocked_tallys_number_is_i_times]
  simp [components,APFOccupant.StripForm.round,crossOne,reenter,Zsqrtd.re_mul,Zsqrtd.im_mul]

theorem readingOnCommonKnock (t : WayN 2 → ℤ) : reading (knockedN t) = reading t := by
  apply propext
  unfold reading
  rw [a_knocked_tallys_number_is_i_times]
  simp [axis,Zsqrtd.re_mul,Zsqrtd.im_mul,or_comm]

/-- Exact integral version of the ratio criterion. Both scaling factors used
in the proof belong to the original number ring. -/
theorem equalRatio {R B : Type*} [CommRing R] (read : R → R → B)
    (scale : ∀ m : R, m ≠ 0 → ∀ a b, read (m*a) (m*b) = read a b)
    {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) (h : a*d = c*b) :
    read a b = read c d := by
  calc
    read a b = read (d*a) (d*b) := (scale d hd a b).symm
    _ = read (b*c) (b*d) := by rw [mul_comm d a,h,mul_comm c b,mul_comm d b]
    _ = read c d := scale b hb c d

end Seeker.Tally141
