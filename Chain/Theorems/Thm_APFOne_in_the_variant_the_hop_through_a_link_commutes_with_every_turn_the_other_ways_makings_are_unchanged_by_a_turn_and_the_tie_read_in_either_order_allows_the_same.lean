/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_in_the_variant_the_hop_through_a_link_commutes_with_every_turn_the_other_ways_makings_are_unchanged_by_a_turn_and_the_tie_read_in_either_order_allows_the_same
title: Closing open items. In the variant, the first way's hop through a link between places commutes with a turn of the first way at any place and with a turn of the second way; a turn of one way leaves which makings of the other way, and of the same way elsewhere, can run; and the one world's tie read in either order allows the same combinations
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 06:08 Pacific (see Def_APFOne_TheVariantWithLinksBetweenPlacesAndAHopOfTheFirstWayThroughALink).
 RULING_the_teed_up_calls_13_to_20_22_23_and_25_as_advised_2026-11-27 (call 25). Pass 230 (the variant).
 Pass 229 (the lemmas on what is open after a turn).
status: Every statement is about the SUPPLIED variant and the SUPPLIED one world. Nothing is derived from the
 inputs. Not shown: the second way's hop; that the declared forms hold in the variant; the grid's own tick
 with links.
statement: in words.
 1. A step up and then down returns, and so does down then up; neither leaves the place where it is.
 2. A way turned over twice is as it was; turning the first and the second commute.
 3. The first way's hop through its link commutes with a turn of the first way at any place.
 4. The first way's hop commutes with a turn of the second way at any place.
 5. In the variant, a turn of a way leaves which makings of the other way can run, and which makings of the
    same way at other places.
 6. The one world's tie read second way first allows exactly the combinations it allows read first way
    first: the two ways on opposite sides.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheVariantWithLinksBetweenPlacesAndAHopOfTheFirstWayThroughALink
import Theorems.Thm_APFOne_in_the_variant_with_links_a_turn_keeps_which_makings_of_the_tie_can_run_and_commutes_with_every_making_of_the_tie_while_a_ways_own_side_is_still_seen

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper1.RecordOccupant

namespace APFOne.Linked

/-- 1. A step up and then down returns, and so does down then up; neither leaves the place. -/
theorem steps_return_and_move (k : Fin 3) (p : V3) :
    stepDown k (stepUp k p) = p ∧ stepUp k (stepDown k p) = p ∧ stepUp k p ≠ p := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · ext <;> fin_cases k <;> simp [stepUp, stepDown]
  · ext <;> fin_cases k <;> simp [stepUp, stepDown]
  · have := congrArg V3.x h
    have h2 := congrArg V3.y h
    have h3 := congrArg V3.z h
    fin_cases k <;> simp [stepUp] at this h2 h3

theorem stepDown_eq_iff (k : Fin 3) (a p : V3) : stepDown k a = p ↔ a = stepUp k p := by
  constructor
  · rintro rfl; exact ((steps_return_and_move k a).2.1).symm
  · rintro rfl; exact (steps_return_and_move k p).1

theorem stepDown_inj (k : Fin 3) (a p : V3) : stepDown k a = stepDown k p ↔ a = p := by
  rw [stepDown_eq_iff, (steps_return_and_move k p).2.1]

/-- 2. A way turned over twice is as it was; turning the first and the second commute. -/
theorem turning_twice_and_turning_both (J : APFPaper6.TwoWays.Joint2) :
    APFOne.TheRing.turnFirst (APFOne.TheRing.turnFirst J) = J ∧
      APFOne.TheRing.turnFirst (APFOne.TheRing.turnSecond J) =
        APFOne.TheRing.turnSecond (APFOne.TheRing.turnFirst J) := by
  rw [APFOne.TheRing.turnFirst_eq, APFOne.TheRing.turnFirst_eq, APFOne.TheRing.turnSecond_eq,
    APFOne.TheRing.turnFirst_eq, APFOne.TheRing.turnSecond_eq]
  exact ⟨rfl, rfl⟩

/-- 3. The first way's hop through its link commutes with a turn of the first way at any place. -/
theorem the_hop_through_a_link_commutes_with_a_turn_of_the_first_way (k : Fin 3) (p : V3) (x : SL2) :
    hop1 k (turn1 p x) = turn1 p (hop1 k x) := by
  obtain ⟨tt, -⟩ := turning_twice_and_turning_both (APFPaper6.TwoWaysGrid.zeroJ)
  have tt' := fun J => (turning_twice_and_turning_both J).1
  have hne := (steps_return_and_move k p).2.2
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
  funext a q
  simp only [hop1, turn1, turnL, turnField, if_true]
  by_cases ha : a = p
  · subst ha
    have hb : ¬ (stepDown k a = a) := fun h => hne ((stepDown_eq_iff k a a).1 h).symm
    simp only [hb, if_false, or_true, if_true, eq_self_iff_true]
    cases x.2 k (stepDown k a) <;> simp [tt']
  · by_cases hb : a = stepUp k p
    · subst hb
      have hd : stepDown k (stepUp k p) = p := (steps_return_and_move k p).1
      simp only [hd, if_true, true_or, ha, if_false, eq_self_iff_true]
      cases x.2 k p <;> simp [tt']
    · have hd1 : ¬ stepDown k a = p := fun h => hb ((stepDown_eq_iff k a p).1 h)
      have hd2 : ¬ stepDown k a = stepDown k p := fun h => ha ((stepDown_inj k a p).1 h)
      simp only [hd1, hd2, ha, or_self, if_false]

/-- 4. The first way's hop commutes with a turn of the second way at any place. -/
theorem the_hop_of_the_first_way_commutes_with_a_turn_of_the_second_way (k : Fin 3) (p : V3) (x : SL2) :
    hop1 k (turn2 p x) = turn2 p (hop1 k x) := by
  have tb := fun J => (turning_twice_and_turning_both J).2
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
  funext a q
  simp only [hop1, turn2, turnL, turnField, Bool.false_eq_true, if_false]
  by_cases hq : q = p <;> cases x.2 k (stepDown k a) <;> simp [hq, tb]

/-- 5. In the variant, a turn of a way leaves which makings of the other way can run, and which makings of
the same way at other places. -/
theorem in_the_variant_a_turn_leaves_the_other_ways_makings_and_the_same_way_elsewhere (p : V3)
    (c : APFPaper6.TiedGrid.Ctx) (q p' : V3) (s : Bool) (hp' : p' ≠ p) (x : SL) :
    (runsL (APFPaper6.TiedGrid.Fr.mk c false q s) (turnL true p x) ↔
        runsL (APFPaper6.TiedGrid.Fr.mk c false q s) x) ∧
      (runsL (APFPaper6.TiedGrid.Fr.mk c true q s) (turnL false p x) ↔
        runsL (APFPaper6.TiedGrid.Fr.mk c true q s) x) ∧
      (runsL (APFPaper6.TiedGrid.Fr.mk c true p' s) (turnL true p x) ↔
        runsL (APFPaper6.TiedGrid.Fr.mk c true p' s) x) := by
  refine ⟨?_, ?_, ?_⟩
  · show APFPaper6.TwoWaysGrid.openSecondAt q s (turnField true p x.1.2) ↔ _
    rw [show turnField true p x.1.2 = fun a b => if a = p then APFOne.TheRing.turnFirst (x.1.2 a b)
      else x.1.2 a b from rfl]
    exact APFOne.TheLink.open_second_after_turning_the_first_way p q s x.1.2
  · show APFPaper6.TwoWaysGrid.openFirstAt q s (turnField false p x.1.2) ↔ _
    rw [show turnField false p x.1.2 = fun a b => if b = p then APFOne.TheRing.turnSecond (x.1.2 a b)
      else x.1.2 a b from rfl]
    exact APFOne.TheLink.open_first_after_turning_the_second_way p q s x.1.2
  · show APFPaper6.TwoWaysGrid.openFirstAt p' s (turnField true p x.1.2) ↔ _
    rw [show turnField true p x.1.2 = fun a b => if a = p then APFOne.TheRing.turnFirst (x.1.2 a b)
      else x.1.2 a b from rfl, APFOne.TheLink.open_first_after_turning_the_first_way, if_neg hp']
    exact Iff.rfl

/-- 6. The one world's tie read second way first allows exactly what it allows read first way first. -/
theorem the_tie_read_in_either_order_allows_the_same (p0 : V3) (x : APFOne.ByTheTie.Two) :
    x ∈ allowed (foundInTurnRev (APFOne.ByTheTie.jointAtTheTie p0)) APFOne.ByTheTie.theTie ↔
      x ∈ allowed (APFOne.ByTheTie.foundInTurn (APFOne.ByTheTie.jointAtTheTie p0)) APFOne.ByTheTie.theTie := by
  rw [APFOne.ByTheTie.found_in_turn_at_the_tie_iff]
  have hall : x ∈ allowed (foundInTurnRev (APFOne.ByTheTie.jointAtTheTie p0)) APFOne.ByTheTie.theTie ↔
      foundInTurnRev (APFOne.ByTheTie.jointAtTheTie p0) () x := by
    constructor
    · intro h; exact h () (Finset.mem_singleton_self _)
    · intro h r _; exact h
  rw [hall, APFOne.ByTheTie.the_joint_at_the_tie_is_the_antisymmetric_joint]
  show (APFPaper6.TwoWays.secondOpen (x 1) APFPaper6.TwoWays.singlet ∧
    APFPaper6.TwoWays.firstOpen (x 0) (APFOne.TheSquare.gainSecond (x 1) APFPaper6.TwoWays.singlet)) ↔ _
  cases h0 : x 0 <;> cases h1 : x 1 <;>
    simp [APFPaper6.TwoWays.secondOpen, APFPaper6.TwoWays.firstOpen, APFPaper6.MarkWorld.SideOpen,
      APFOne.TheSquare.gainSecond, APFPaper6.MarkWorld.partOn, APFPaper6.TwoWays.singlet]

end APFOne.Linked
