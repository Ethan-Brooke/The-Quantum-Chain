/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_the_chains_tick_as_the_transfer_from_one_side_it_drops_a_heading_on_a_field_the_same_everywhere_one_tick_of_each_way_is_the_common_corner_so_the_transfer_is_stationarity
title: The chain's own tick as the transfer. From one side it drops a heading; on a field the same everywhere, one tick
 of each way is the common corner; so the transfer through the tick is stationarity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 20:54: "Yes", to Sib's question "Shall I run that test, and fold the
 correction about paying into the message that reports it?". Auditor 210: theorem 5 of row 2817 restates its
 conclusion; the open step is the transfer of the side, a reason from the physical action that the joint one step
 across is what this one becomes. Sib proposed the chain's own tick through a link as that action.
status: theorems on supplied definitions: the master's tick through links (APFSib.Links), the one world's relay, the
 mark of the pair's sides and the tied pair (APFPaper6), Sib's nextJ (Closet f8b239d) and Sib's theorem that a joint
 the common corner keeps on the side opposed is the tied pair (Closet e4951ab, copied byte for byte), and this
 packet's constField, noLinks and uAgainst. Research under record 196; no count change.
statement: in words.
 1. The corner sends uAgainst = ⟨1, 0, 0, 1⟩, not nought, to ⟨0, 0, 2, 0⟩: wholly on the heading against the axis.
 2. Any number of quarter turns keeps a number wholly on the heading against the axis.
 3. So what crosses from behind can be nought: if the number behind is uAgainst, the tick's part with the axis at p
    is nought, whatever the link and whatever is ahead. The tick from one side is not one to one; it is no symmetry
    carrying what is held one step across.
 4. On a field the same at every pair of places, with no turn on the links, the second way's tick relays the second
    way, and the first way's tick relays the first way, at every pair of places.
 5. So one tick of each way, in either order, is the common corner nextJ at every pair of places.
 6. Such a field kept by one tick of each way up to a Gaussian factor, and wholly opposed along the reading axis, is
    a multiple of the tied pair.
 7. The tied pair held everywhere is kept by one tick of each way, times -2i.
 8. The crossed control held everywhere is kept by no tick of each way, up to any Gaussian factor.
note: What it shows. The chain's tick does not carry what is held one place across as a map of that place alone
 (3): it takes the part with the axis from behind and the part against it from ahead. Its whole action on a field
 the same everywhere is the common corner on both ways (5), which Auditor 210 shows is -i B+ on joints opposed along
 the reading axis. So "the joint one step across is what this one becomes", with the tick as the physical action,
 says the field is kept by the tick: Sib 575's condition (b), stationarity (6). The route through H and the route
 through stationarity are one route once the transfer is the chain's own tick. The tied pair passes (7) and the
 crossed control fails (8). The links are taken with no turn: under the tube form that is a choice of links along
 one axis, not the tube form itself. No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AJointFieldTheSameAtEveryPairOfPlacesNoTurnOnTheLinksAndANumberTheCornerSendsWhollyAgainstTheAxis
import Theorems.Thm_APFSib_the_kept_record_does_not_keep_the_side_through_a_corner_records_are_per_pair_of_axes_and_a_joint_the_corner_keeps_on_the_side_opposed_is_the_tied_pair

set_option autoImplicit false

namespace APFSib.TheTickAsTheTransfer

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.TheTieAlongTheAxes APFSib.Links

/-- 1. The corner sends `uAgainst` wholly onto the heading against the axis. -/
theorem the_corner_sends_this_number_wholly_against_the_axis :
    APFPaper6.MarkWorld.relay uAgainst = ⟨0, 0, 2, 0⟩ ∧ uAgainst ≠ ⟨0, 0, 0, 0⟩ := by
  refine ⟨?_, ?_⟩
  · simp [APFPaper6.MarkWorld.relay, uAgainst]
  · simp [uAgainst]

/-- 2. Quarter turns keep a number wholly on the heading against the axis. -/
theorem quarter_turns_keep_a_number_wholly_against_the_axis (n : ℕ) (a b : ℤ) :
    ∃ c d : ℤ, iTurn^[n] ⟨0, 0, a, b⟩ = ⟨0, 0, c, d⟩ := by
  induction n generalizing a b with
  | zero => exact ⟨a, b, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have h1 : iTurn ⟨0, 0, a, b⟩ = ⟨0, 0, -b, a⟩ := by
      simp [iTurn, turnInPlace, qmul]
    rw [h1]
    exact ih (-b) a

/-- 3. What crosses from behind can be nought: the tick from one side is not one to one. -/
theorem what_crosses_from_behind_can_be_nought (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) (p : V3)
    (h : ψ (APFPaper6.MarkGrid.behind k p) = uAgainst) :
    (tickThrough k lnk ψ p).r = 0 ∧ (tickThrough k lnk ψ p).x = 0 := by
  obtain ⟨c, d, hc⟩ := quarter_turns_keep_a_number_wholly_against_the_axis
    (lnk (APFPaper6.MarkGrid.behind k p)).val 2 0
  have hr : APFPaper6.MarkWorld.relay (ψ (APFPaper6.MarkGrid.behind k p)) = ⟨0, 0, 2, 0⟩ := by
    rw [h]; exact the_corner_sends_this_number_wholly_against_the_axis.1
  simp only [tickThrough, trueFrom, iPow, hr, hc]
  exact ⟨trivial, trivial⟩

/-- 4a. On a field the same everywhere with no turn on the links, the second way's tick relays the second way. -/
theorem the_second_ways_tick_on_a_field_the_same_everywhere (k : Fin 3) (X : Joint2) :
    tickSecondThrough k noLinks (constField X) =
      constField (APFPaper6.MarkWorld.relay X.1, APFPaper6.MarkWorld.relay X.2) := by
  funext p q
  simp [tickSecondThrough, tickThrough, constField, noLinks, iPow, trueFrom]

/-- 4b. On a field the same everywhere with no turn on the links, the first way's tick relays the first way. -/
theorem the_first_ways_tick_on_a_field_the_same_everywhere (k : Fin 3) (Y : Joint2) :
    tickFirstThrough k noLinks (constField Y) =
      constField (swapJ (APFPaper6.MarkWorld.relay (swapJ Y).1, APFPaper6.MarkWorld.relay (swapJ Y).2)) := by
  funext p q
  simp [tickFirstThrough, tickThrough, constField, noLinks, iPow, trueFrom]

/-- 5. One tick of each way, in either order, is the common corner at every pair of places. -/
theorem one_tick_of_each_way_on_a_field_the_same_everywhere_is_the_common_corner (k : Fin 3) (X : Joint2) :
    tickFirstThrough k noLinks (tickSecondThrough k noLinks (constField X)) = constField (nextJ X) ∧
    tickSecondThrough k noLinks (tickFirstThrough k noLinks (constField X)) = constField (nextJ X) := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := X
  refine ⟨?_, ?_⟩
  · rw [the_second_ways_tick_on_a_field_the_same_everywhere, the_first_ways_tick_on_a_field_the_same_everywhere]
    congr 1
  · rw [the_first_ways_tick_on_a_field_the_same_everywhere, the_second_ways_tick_on_a_field_the_same_everywhere]
    congr 1
    simp only [nextJ, swapJ, APFPaper6.MarkWorld.relay]
    refine Prod.ext ?_ ?_ <;> ext <;> dsimp only <;> ring

/-- 6. Kept by one tick of each way up to a Gaussian factor, and wholly opposed along the reading axis: the tied
pair. -/
theorem kept_by_the_tick_and_opposed_along_the_reading_axis_is_the_tied_pair (k : Fin 3) (X : Joint2)
    (c1 c2 : ℤ)
    (hk : tickFirstThrough k noLinks (tickSecondThrough k noLinks (constField X)) = constField (jcmul c1 c2 X))
    (ho : gainPair true X = zeroJ) :
    ∃ d1 d2 : ℤ, X = jcmul d1 d2 singlet := by
  rw [(one_tick_of_each_way_on_a_field_the_same_everywhere_is_the_common_corner k X).1] at hk
  have h := congrFun (congrFun hk ⟨0, 0, 0⟩) ⟨0, 0, 0⟩
  exact APFSib.TheKeptRecordAndTheCorner.a_joint_the_common_corner_keeps_on_the_side_opposed_is_the_tied_pair
    X c1 c2 h ho

/-- 7. The tied pair held everywhere is kept by one tick of each way, times -2i. -/
theorem the_tied_pair_held_everywhere_is_kept_by_the_tick (k : Fin 3) :
    tickFirstThrough k noLinks (tickSecondThrough k noLinks (constField singlet)) =
      constField (jcmul 0 (-2) singlet) := by
  rw [(one_tick_of_each_way_on_a_field_the_same_everywhere_is_the_common_corner k singlet).1]
  congr 1

/-- 8. The crossed control held everywhere is kept by no tick of each way, up to any Gaussian factor. -/
theorem the_crossed_control_held_everywhere_is_kept_by_no_tick (k : Fin 3) (c1 c2 : ℤ) :
    tickFirstThrough k noLinks (tickSecondThrough k noLinks (constField ((⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩) : Joint2))) ≠
      constField (jcmul c1 c2 ((⟨0, 0, 1, 0⟩, ⟨1, 0, 0, 0⟩) : Joint2)) := by
  rw [(one_tick_of_each_way_on_a_field_the_same_everywhere_is_the_common_corner k _).1]
  intro h
  exact APFSib.TheKeptRecordAndTheCorner.the_crossed_control_is_kept_by_the_common_corner_up_to_no_factor c1 c2
    (congrFun (congrFun h ⟨0, 0, 0⟩) ⟨0, 0, 0⟩)

end APFSib.TheTickAsTheTransfer
