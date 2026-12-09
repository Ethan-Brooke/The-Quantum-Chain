/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_the_bridge_at_nought_links_its_occupants_knock_at_a_point_and_its_common_knock_are_row_478s_knocks_read_through_the_number_of_the_tally
title: The bridge at nought links: its occupant's knock at a point turns the number there by the unit and leaves every
 other place; read through the number of the tally, with every ring held, it is row 478's knock at that point; and the
 bridge's common knock is row 478's common knock read the same way
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 07:56 Pacific: "Let's do 1-3". A direction; not a ruling.
 Row 478 (record 122: the occupant's own step at its point; Sib's BASIS 28 second, MSG 232: its six definitions are
 names). The definitions file beside this one (row 486).
status: PROVED, of the definitions on file. Statements 3 and 4 are said on row 478's hypothesis that every ring is
 held, as row 478's statement 2 is.
statement: in words.
 1. The occupant's knock at q turns the number at q by the unit.
 2. It leaves the number at every other place.
 3. With every ring held, the number of the tally of row 478's field knocked at q is the bridge's knock at q of the
    field's numbers.
 4. With every ring held, the number of the tally of row 478's field knocked at every point is the bridge's common
    knock of the field's numbers.
 5. The occupant's knock at q leaves a field that is nought at q as it was.
note: Beside the chain. It ties the bridge's two knock steps to the chain's field end, where row 478 stands. No lane.
 No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheBridgeAtNoughtLinksOnTheOneWorldItsStepsTheTickTheCommonKnockAndTheOccupantsKnockAtAPointItsMeasurementsEffectsMixturesReadingsAndMatrices
import Theorems.Thm_APFOne_on_the_chains_field_end_the_occupants_knock_turns_its_point_alone_knocks_at_two_points_commute_together_they_are_the_common_knock_which_goes_with_every_move_one_alone_does_not

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.BridgeAtNought

/-- 1. The occupant's knock at `q` turns the number at `q` by the unit. -/
theorem the_occupants_knock_at_a_point_turns_the_number_there_by_the_unit (q : V3) (ψ : V3 → Num4) :
    knockAt q ψ q = iTurn (ψ q) := by
  unfold knockAt
  rw [if_pos ⟨rfl, rfl, rfl⟩]

/-- 2. It leaves the number at every other place. -/
theorem the_occupants_knock_at_a_point_leaves_every_other_place (q : V3) (ψ : V3 → Num4) (p : V3)
    (hp : p ≠ q) : knockAt q ψ p = ψ p := by
  unfold knockAt
  rw [if_neg (fun h => hp ((APFOne.OnePointKnock.the_point_test_is_equality p q).1 h))]

/-- 3. With every ring held, row 478's knock at `q`, read through the number of the tally, is the bridge's knock at
`q`. -/
theorem with_every_ring_held_row_478s_knock_at_a_point_read_through_the_tally_is_the_bridges_knock_there
    (q : V3) (FF : APFOne.FamilyOnTheRing.FamilyField)
    (hs : ∀ p, ∀ c ∈ FF p, APFPaper5.K1.SideAndRing.held c.1 ∧ APFPaper5.K1.SideAndRing.held c.2) :
    APFOne.OnePointKnock.numField (APFOne.OnePointKnock.knockAtPoint q FF) =
      knockAt q (APFOne.OnePointKnock.numField FF) := by
  funext p
  by_cases hp : p = q
  · subst hp
    rw [the_occupants_knock_at_a_point_turns_the_number_there_by_the_unit,
      APFOne.OnePointKnock.with_every_ring_held_the_knock_at_one_point_turns_the_number_there_by_the_unit p FF hs]
    rfl
  · rw [the_occupants_knock_at_a_point_leaves_every_other_place q _ p hp,
      APFOne.OnePointKnock.the_knock_at_one_point_leaves_the_number_at_every_other_point q FF p hp]

/-- 4. With every ring held, row 478's common knock, read through the number of the tally, is the bridge's common
knock. -/
theorem with_every_ring_held_row_478s_common_knock_read_through_the_tally_is_the_bridges_common_knock
    (FF : APFOne.FamilyOnTheRing.FamilyField)
    (hs : ∀ p, ∀ c ∈ FF p, APFPaper5.K1.SideAndRing.held c.1 ∧ APFPaper5.K1.SideAndRing.held c.2) :
    APFOne.OnePointKnock.numField (APFOne.OnePointKnock.knockEveryPoint FF) =
      fun p => iTurn (APFOne.OnePointKnock.numField FF p) := by
  funext p
  have e : APFOne.OnePointKnock.numField (APFOne.OnePointKnock.knockEveryPoint FF) p =
      APFOne.OnePointKnock.numField (APFOne.OnePointKnock.knockAtPoint p FF) p := by
    unfold APFOne.OnePointKnock.numField
    rw [APFOne.OnePointKnock.the_common_knock_at_each_point_is_that_points_own_knock_there]
  rw [e, APFOne.OnePointKnock.with_every_ring_held_the_knock_at_one_point_turns_the_number_there_by_the_unit p FF hs]
  rfl

/-- 5. The occupant's knock at `q` leaves a field nought at `q` as it was. -/
theorem the_occupants_knock_at_a_point_where_the_field_is_nought_leaves_the_field (q : V3) (ψ : V3 → Num4)
    (h : ψ q = ⟨0, 0, 0, 0⟩) : knockAt q ψ = ψ := by
  funext p
  by_cases hp : p = q
  · subst hp
    rw [the_occupants_knock_at_a_point_turns_the_number_there_by_the_unit, h]
    rfl
  · exact the_occupants_knock_at_a_point_leaves_every_other_place q ψ p hp

end APFOne.BridgeAtNought
