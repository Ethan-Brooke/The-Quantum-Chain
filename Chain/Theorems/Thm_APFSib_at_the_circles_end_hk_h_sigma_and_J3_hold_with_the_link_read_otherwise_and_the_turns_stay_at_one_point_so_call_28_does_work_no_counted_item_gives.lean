/-
APF Foundation Ledger — theorem node (Sib, atom pass 4, 2026-12-11; not gated, not reviewed)
name: APFSib_at_the_circles_end_hk_h_sigma_and_J3_hold_with_the_link_read_otherwise_and_the_turns_stay_at_one_point_so_call_28_does_work_no_counted_item_gives
title: At the circle's end, hk, hσ and J3 hold with the link read otherwise, and the turns stay at one point: so call 28
 does work, and no counted item gives it
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-11 14:51 ("proceed as advised"): atom pass 4, whether call 28 (links are read as
 contexts are; the circle's hread) can leave by theorem. Auditor 077: AT17 is a case of AT16's universal clause.
 Record 147: a merge counts as its parts, and record 141's merge of call 28 into call 8 was counted so. Built on
 the master's circle's end under record 143 (its statement 4, hread : ∀ l, cross l 1 = numN (carried l) 0) and its
 crossings definitions.
status: PROVED (standard axioms).
statement: in words. One link, crossing by multiplication by one, walking back by the mirror, carrying row 525's three
 held ways (two of one way, one a knock from it).
 1. hk holds: the crossing respects multiplication by i.
 2. hσ holds: the mirror changes something.
 3. J3 holds of the ways the link carries.
 4. Every run's number is one.
 5. So the turns runs carry stay at one point of the circle: they come near no other point.
 6. So hread fails here, and hk, hσ and J3 together do not give hread: the circle's end needs it.
note: What it does to call 28. Nothing counted at the circle's end other than hk and hσ speaks of the crossing; the
 definitions it reaches (numN, waysN, WayN) are about ways, not crossings. Items 1 to 6 show hk, hσ and J3 do not
 give hread. So call 28 cannot leave by a theorem from what the circle's end counts: it is the bridge from the ways
 a link carries (J3) to the number its crossing has (the conclusion). What remains is a counting question, not a
 proof: record 141 says one sentence, "whatever holds or carries held ways is read as the number of those ways",
 and record 147 counts that merge as its parts, call 8 at contexts and call 28 at links. Whether one universal
 sentence that names its two cases counts once is the author's to rule; Auditor 077 reads it as once. This file
 does not argue it either way. Sib's advice of 14:48, that call 28 was the cleanest to take out, is withdrawn as
 a claim of proof. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOccupant_J3_as_ruled_in_record_143_some_link_carries_ways_both_sides_surviving_in_unequal_amounts_exactly_when_its_number_never_comes_back_and_the_circles_end_under_it

set_option autoImplicit false

namespace APFSib.CallTwentyEight

open APFOccupant.AnyRings APFOccupant.Crossings APFOriented

/-- **1. hk holds** for the crossing by multiplication by one. -/
theorem the_crossing_by_one_respects_i :
    ∀ (l : Unit) (z : GaussianInt), (fun _ : Unit => AddMonoidHom.id GaussianInt) l (iG * z) =
      iG * (fun _ : Unit => AddMonoidHom.id GaussianInt) l z := by
  intro l z
  rfl

/-- **2. hσ holds** for the mirror. -/
theorem the_mirror_changes_something : ∃ z, (starRingEnd GaussianInt) z ≠ z := ⟨iG, by decide⟩

/-- **3. J3 holds** of row 525's three held ways. -/
theorem J3_holds_of_the_three_ways :
    omult oppN threeWays (0, false, false) ≠ 0 ∧ omult oppN threeWays (0, false, true) ≠ 0 ∧
      omult oppN threeWays (0, false, false) ≠ omult oppN threeWays (0, false, true) ∧
      omult oppN threeWays (0, false, false) ≠ -omult oppN threeWays (0, false, true) :=
  APFOccupant.J3.three_ways_and_the_W04_field_meet_J3.1

/-- **4. Every run's number is one.** -/
theorem every_runs_number_is_one (w : List (Unit × Bool)) :
    runNum (fun _ => AddMonoidHom.id GaussianInt) (starRingEnd GaussianInt) w = 1 := by
  have hmap : ∀ w : List (Unit × Bool), ∀ z,
      runMap (fun _ => AddMonoidHom.id GaussianInt) (starRingEnd GaussianInt) w z = z := by
    intro w
    induction w with
    | nil => intro z; rfl
    | cons h w ih =>
      intro z
      simp only [runMap, Function.comp, ih]
      unfold hopMap
      split_ifs
      · rfl
      · simp
  exact hmap w 1

/-- **5. The turns runs carry stay at one point:** they are not dense in the circle. -/
theorem the_turns_stay_at_one_point :
    ¬ DenseRange (fun w : List (Unit × Bool) =>
      turnOf (runNum (fun _ => AddMonoidHom.id GaussianInt) (starRingEnd GaussianInt) w)) := by
  intro h
  set a : Circle := turnOf 1 with ha
  have hsub : Set.range (fun w : List (Unit × Bool) =>
      turnOf (runNum (fun _ => AddMonoidHom.id GaussianInt) (starRingEnd GaussianInt) w)) ⊆ {a} := by
    rintro _ ⟨w, rfl⟩
    show turnOf (runNum (fun _ => AddMonoidHom.id GaussianInt) (starRingEnd GaussianInt) w) ∈ ({a} : Set Circle)
    rw [every_runs_number_is_one]
    exact Set.mem_singleton a
  have hcl := closure_minimal hsub isClosed_singleton
  have hneg : -a = a := hcl (h (-a))
  have hc : ((-a : Circle) : ℂ) = (a : ℂ) := by rw [hneg]
  rw [Circle.coe_neg] at hc
  have h0 : (a : ℂ) = 0 := by linear_combination -hc / 2
  exact Circle.coe_ne_zero a h0

/-- **6. So hread fails here:** hk, hσ and J3 hold, and the circle's end's conclusion fails, so the link is not read
as the number of the ways it carries. hk, hσ and J3 together do not give hread. -/
theorem hk_h_sigma_and_J3_do_not_give_hread :
    (∀ (l : Unit) (z : GaussianInt), (fun _ : Unit => AddMonoidHom.id GaussianInt) l (iG * z) =
        iG * (fun _ : Unit => AddMonoidHom.id GaussianInt) l z) ∧
      (∃ z, (starRingEnd GaussianInt) z ≠ z) ∧
      (omult oppN threeWays (0, false, false) ≠ 0 ∧ omult oppN threeWays (0, false, true) ≠ 0 ∧
        omult oppN threeWays (0, false, false) ≠ omult oppN threeWays (0, false, true) ∧
        omult oppN threeWays (0, false, false) ≠ -omult oppN threeWays (0, false, true)) ∧
      ¬ (∀ l : Unit, (fun _ : Unit => AddMonoidHom.id GaussianInt) l 1 = numN ((fun _ : Unit => threeWays) l) 0) := by
  refine ⟨the_crossing_by_one_respects_i, the_mirror_changes_something, J3_holds_of_the_three_ways, ?_⟩
  intro hread
  exact the_turns_stay_at_one_point
    (APFOccupant.J3.the_circles_end_under_record_143 (fun _ => AddMonoidHom.id GaussianInt)
      the_crossing_by_one_respects_i (starRingEnd GaussianInt) the_mirror_changes_something
      (fun _ => threeWays) hread () J3_holds_of_the_three_ways)

end APFSib.CallTwentyEight
