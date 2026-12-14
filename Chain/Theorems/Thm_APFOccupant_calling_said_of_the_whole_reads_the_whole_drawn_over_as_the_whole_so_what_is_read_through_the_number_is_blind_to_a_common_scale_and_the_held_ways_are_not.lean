/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-12-12; not gated, not reviewed)
name: APFOccupant_calling_said_of_the_whole_reads_the_whole_drawn_over_as_the_whole_so_what_is_read_through_the_number_is_blind_to_a_common_scale_and_the_held_ways_are_not
title: Calling said of the whole reads the whole drawn over as the whole. So what is read through the number is
 blind to a common whole scale, and no reading through the number that tells every number apart keeps calling of
 the whole. The ratio of two rings keeps it. The held ways are not blind: the whole drawn m times over holds |m|
 times the ways, so a tally drawn over reads as the tally and holds more
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-12 08:38 Pacific: "derive a", answering the tee-up of 08:45
 (TEE_UP_by_the_builder_the_scale_reading_for_S…): option (A), calling said of the whole, with epsilon written in.
 Before it, 08:36: "yes, leets do it... remember epsilon". Sib's MSG 405 states the requirement (the occupant
 reads numbers only up to a common scale) and the candidate. Drawn on: the calculus's first equation (a call made
 again is the call); the basement's sentence on oriented multiplicity, scoped away from the calculus
 (2026-12-09.1); call 8 (record 141, a whole read as the number of its ways); record 106 (each held way uses
 epsilon of its context's capacity; A2 realizes the cheapest tally).
status: PROVED as stated, about SUPPLIED definitions. Nothing is derived from the inputs.
statement: in words.
 1. The whole drawn once over is the whole.
 2. The number of the whole drawn m times over is m times its number, ring by ring.
 3. Under calling of the whole, the whole drawn m times over (m at least one) is read as the whole.
 4. So a reading through the number, under calling of the whole, reads m times a number as the number: it is
    blind to a common whole scale.
 5. So no reading through the number that tells every number apart keeps calling of the whole, unless the
    number is nought. A faithful reading of the number and calling of the whole cannot both hold.
 6. The ratio of two rings' numbers keeps calling of the whole and reads through the number.
 7. The whole drawn m times over holds |m| times the ways.
 8. Drawn over twice or more, a tally that holds any way holds more ways.
 9. So under calling of the whole, a tally drawn over (m at least two) reads as the tally and holds more ways:
    at epsilon a way (record 106), it uses more capacity, and A2's cheapest tally of a reading is never one
    drawn over.
note: The reading. This is option (A) of the tee-up, derived from its premise. Given calling said of the whole,
 and call 8's reading through the number, the scale reading follows (statements 3 to 5): the occupant reads
 numbers only up to a common whole scale. It does not clash with oriented multiplicity or with epsilon. The held
 ways scale (statement 7), and capacity sees the scale the reading cannot (statements 8 and 9). So epsilon and A2
 fix the scale that no reading of the whole sees.
 What stays a reading. CallingOfTheWhole itself: that the occupant's reading of the whole obeys the calculus's
 first equation. The case for it on file: the held distinctions are forms of the mark (installed, 2026-12-06.1),
 and the calculus is the calculus of those forms. Whether that is a reading of installed sentences or a new
 sentence is record 147's question, for the count walk and the author.
 What is not shown.
 - The common reverse (m = -1) and the common knock: here they come from record 153 (a common phase is
   record-null) and Sib's MSG 401, not from calling.
 - That every reading of two rings is a function of their ratio. The ratio is one reading that keeps calling
   of the whole (statement 6), not the only one.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOccupant_TheWholeDrawnOverCallingSaidOfTheWholeReadingThroughTheNumberHeldWaysAtEpsilonEachAndTheRatioOfTwoRings
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace APFOccupant.ScaleReading

open APFOccupant.AnyRings

variable {n : ℕ}

theorem drawn_once_over_is_the_whole (t : WayN n → ℤ) : drawnOver 1 t = t := by
  funext v; simp [drawnOver]

theorem the_number_of_the_whole_drawn_over_is_the_number_drawn_over (m : ℤ) (t : WayN n → ℤ) (k : Fin n) :
    numN (drawnOver m t) k = (m : GaussianInt) * numN t k := by
  simp only [numN, drawnOver, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  ring

theorem calling_of_the_whole_reads_the_whole_drawn_over_as_the_whole {β : Type*} (R : (WayN n → ℤ) → β)
    (hC : CallingOfTheWhole R) (t : WayN n → ℤ) (m : ℕ) (hm : 1 ≤ m) : R (drawnOver m t) = R t := by
  induction m, hm using Nat.le_induction with
  | base => simp [drawn_once_over_is_the_whole]
  | succ k hk ih => rw [Nat.cast_succ, hC t k hk, ih]

theorem so_what_is_read_through_the_number_is_blind_to_a_common_whole_scale {β : Type*}
    (R : (WayN n → ℤ) → β) (g : (Fin n → GaussianInt) → β) (hC : CallingOfTheWhole R)
    (hN : ReadsThroughTheNumber R g) (t : WayN n → ℤ) (m : ℕ) (hm : 1 ≤ m) :
    g (fun k => (m : GaussianInt) * numN t k) = g (numN t) := by
  have h := calling_of_the_whole_reads_the_whole_drawn_over_as_the_whole R hC t m hm
  rw [hN, hN] at h
  have e : numN (drawnOver (m : ℤ) t) = fun k => (m : GaussianInt) * numN t k := by
    funext k; rw [the_number_of_the_whole_drawn_over_is_the_number_drawn_over]; push_cast; ring
  rwa [e] at h

theorem no_reading_through_the_number_that_tells_every_number_apart_keeps_calling_of_the_whole {β : Type*}
    (R : (WayN n → ℤ) → β) (g : (Fin n → GaussianInt) → β) (hC : CallingOfTheWhole R)
    (hN : ReadsThroughTheNumber R g) (hg : Function.Injective g) (t : WayN n → ℤ) : numN t = 0 := by
  have h := so_what_is_read_through_the_number_is_blind_to_a_common_whole_scale R g hC hN t 2 (by norm_num)
  have h2 := hg h
  funext k
  have hk := congrFun h2 k
  simp only [Pi.zero_apply]
  have : ((2 : ℕ) : GaussianInt) * numN t k - numN t k = 0 := by rw [hk, sub_self]
  have e : ((2 : ℕ) : GaussianInt) * numN t k - numN t k = numN t k := by push_cast; ring
  rw [e] at this
  exact this

theorem the_ratio_of_two_rings_keeps_calling_of_the_whole : CallingOfTheWhole ratioOfTwo := by
  intro t k hk
  simp only [ratioOfTwo, the_number_of_the_whole_drawn_over_is_the_number_drawn_over]
  push_cast
  simp only [map_mul, map_add, map_natCast, map_one]
  have h1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h2 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [mul_div_mul_left _ _ h1, mul_div_mul_left _ _ h2]

theorem the_ratio_reads_through_the_number :
    ReadsThroughTheNumber ratioOfTwo (fun z : Fin 2 → GaussianInt => ((z 0 : GaussianInt) : ℂ) / ((z 1 : GaussianInt) : ℂ)) :=
  fun _ => rfl

theorem the_whole_drawn_over_holds_m_times_the_ways (m : ℤ) (t : WayN n → ℤ) :
    heldWays (drawnOver m t) = m.natAbs * heldWays t := by
  simp only [heldWays, drawnOver, Int.natAbs_mul, Finset.mul_sum]

theorem drawn_over_twice_or_more_it_holds_more_ways (m : ℤ) (hm : 2 ≤ m.natAbs) (t : WayN n → ℤ)
    (ht : heldWays t ≠ 0) : heldWays t < heldWays (drawnOver m t) := by
  rw [the_whole_drawn_over_holds_m_times_the_ways]
  have : 0 < heldWays t := Nat.pos_of_ne_zero ht
  nlinarith

theorem a_tally_drawn_over_reads_as_the_tally_and_holds_more_ways {β : Type*} (R : (WayN n → ℤ) → β)
    (hC : CallingOfTheWhole R) (t : WayN n → ℤ) (m : ℕ) (hm : 2 ≤ m) (ht : heldWays t ≠ 0) :
    R (drawnOver m t) = R t ∧ heldWays t < heldWays (drawnOver m t) :=
  ⟨calling_of_the_whole_reads_the_whole_drawn_over_as_the_whole R hC t m (by omega),
    drawn_over_twice_or_more_it_holds_more_ways m (by simpa using hm) t ht⟩

end APFOccupant.ScaleReading
