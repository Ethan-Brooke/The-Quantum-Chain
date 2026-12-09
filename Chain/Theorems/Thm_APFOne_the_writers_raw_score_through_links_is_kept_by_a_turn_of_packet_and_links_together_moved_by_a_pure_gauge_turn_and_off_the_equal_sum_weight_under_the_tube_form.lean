/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 346, 2026-12-02; not gated, not reviewed)
name: APFOne_the_writers_raw_score_through_links_is_kept_by_a_turn_of_packet_and_links_together_moved_by_a_pure_gauge_turn_and_off_the_equal_sum_weight_under_the_tube_form
title: The writer's raw score through links: kept by a turn of packet and links together, moved by a pure gauge
 turn of the packet's second source, and off the equal-sum weight under the tube form
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-12-02 14:43 Pacific: "do some archiving, then lets assessl8 against
 guage and quantum form". Row 291 (Seeker's packet, controls and the writer's first write, carried) and row 292
 (L8 joined in the link-free one world). Sib's tick through links and turn at each place
 (Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace: tickSecondThrough, turnLinks, turnSecondAtEach). The
 tube form, the world of record's links by the author's word of 2026-11-27 13:31 (APFOne.TubeForm.tubeFormLinks).
status: PROVED, each by decide +kernel on the numbers, with no hypothesis.
statement: in words. Throughout, the second way flies from Seeker's packet for a control state (false or true)
 by three ticks along axes 1, 2 and 0, each read through links; the number read is the weight of the side gained
 by the writer's making at the site (0,0,0), whose sixteenth is row 291's raw score.
 1. (through_no_links) With every link nought: 16 for the first control and 8 for the second, as in row 291.
 2. (kept_when_packet_and_links_turn_together) Turn the second way at the second source's two places
    (-1,1,-1) and (1,-1,1) by n quarter turns, packet and links together: 16 and 8 for every n.
 3. (kept_by_a_turn_at_the_site) A pure gauge turn of the links at the site alone, packet unturned: 16 and 8
    for every n.
 4. (moved_by_a_pure_gauge_turn_of_the_second_source) The same turn of the links at the second source's places,
    packet unturned: for the first control 16, 8, 0, 8 as n is 0, 1, 2, 3; for the second 8, 16, 8, 0.
 5. (under_the_tube_form) Through the tube form's links: 12 for the first control and 4 for the second, while
    the weight that arrives at the site is 16 for both.
note: What it shows. The world's flight and the writer's reading are gauge covariant: a turn of packet and links
 together, or at the reading place, changes nothing. But Seeker's packet is laid down with fixed phases at
 four separate places, so a pure gauge turn of its second source alone, one that changes no loop count, moves
 the score through the two-path pattern 1, 1/2, 0, 1/2. The equal-sum identity of rows 291 and 292 holds in the
 link-free one world, where every link is nought. Under the world of record's own links the same packet scores
 3/4 and 1/4, not 1 and 1/2. Nothing here says a score or a weight is a probability. No lane. No claim that the
 transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to
 K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_after_the_common_flight_the_writers_first_write_leaves_the_raw_score_at_the_equal_sum_weight_of_the_native_preparation_carried_from_Seekers_tree
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace

set_option autoImplicit false

namespace APFOne.WriterGaugeThm

open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFSib.Links
open APFOne.Seeker.IndependentInlet (packet)
open APFOne.Seeker.SibCoherentCarrier (control)

/-- **With every link nought: 16 and 8, as in row 291.** -/
theorem through_no_links (b : Bool) :
    TwoWays.jweight (gainPair false
      ((tickSecondThrough 0 (fun _ => 0) (tickSecondThrough 2 (fun _ => 0)
        (tickSecondThrough 1 (fun _ => 0) (packet (control b))))) ⟨0,0,0⟩ ⟨0,0,0⟩))
      = if b then 8 else 16 := by
  cases b <;> decide +kernel

/-- **Packet and links turned together at the second source's places: kept.** -/
theorem kept_when_packet_and_links_turn_together (b : Bool) (n : ZMod 4) :
    let g : V3 → ZMod 4 := fun p => if p = ⟨-1,1,-1⟩ ∨ p = ⟨1,-1,1⟩ then n else 0
    TwoWays.jweight (gainPair false
      ((tickSecondThrough 0 (turnLinks 0 g (fun _ => 0)) (tickSecondThrough 2 (turnLinks 2 g (fun _ => 0))
        (tickSecondThrough 1 (turnLinks 1 g (fun _ => 0)) (turnSecondAtEach g (packet (control b)))))) ⟨0,0,0⟩ ⟨0,0,0⟩))
      = if b then 8 else 16 := by
  cases b <;> fin_cases n <;> decide +kernel

/-- **A pure gauge turn at the reading place alone: kept.** -/
theorem kept_by_a_turn_at_the_site (b : Bool) (n : ZMod 4) :
    let g : V3 → ZMod 4 := fun p => if p = ⟨0,0,0⟩ then n else 0
    TwoWays.jweight (gainPair false
      ((tickSecondThrough 0 (turnLinks 0 g (fun _ => 0)) (tickSecondThrough 2 (turnLinks 2 g (fun _ => 0))
        (tickSecondThrough 1 (turnLinks 1 g (fun _ => 0)) (packet (control b))))) ⟨0,0,0⟩ ⟨0,0,0⟩))
      = if b then 8 else 16 := by
  cases b <;> fin_cases n <;> decide +kernel

/-- **A pure gauge turn of the second source alone moves the score through the two-path pattern.** -/
theorem moved_by_a_pure_gauge_turn_of_the_second_source (b : Bool) (n : ZMod 4) :
    let g : V3 → ZMod 4 := fun p => if p = ⟨-1,1,-1⟩ ∨ p = ⟨1,-1,1⟩ then n else 0
    TwoWays.jweight (gainPair false
      ((tickSecondThrough 0 (turnLinks 0 g (fun _ => 0)) (tickSecondThrough 2 (turnLinks 2 g (fun _ => 0))
        (tickSecondThrough 1 (turnLinks 1 g (fun _ => 0)) (packet (control b))))) ⟨0,0,0⟩ ⟨0,0,0⟩))
      = if b then ![8, 16, 8, 0] n else ![16, 8, 0, 8] n := by
  cases b <;> fin_cases n <;> decide +kernel

/-- **Under the tube form: 12 and 4, with 16 arriving.** -/
theorem under_the_tube_form (b : Bool) :
    TwoWays.jweight ((tickSecondThrough 0 (APFOne.TubeForm.tubeFormLinks 0) (tickSecondThrough 2
        (APFOne.TubeForm.tubeFormLinks 2) (tickSecondThrough 1 (APFOne.TubeForm.tubeFormLinks 1)
          (packet (control b))))) ⟨0,0,0⟩ ⟨0,0,0⟩) = 16 ∧
    TwoWays.jweight (gainPair false
      ((tickSecondThrough 0 (APFOne.TubeForm.tubeFormLinks 0) (tickSecondThrough 2 (APFOne.TubeForm.tubeFormLinks 2)
        (tickSecondThrough 1 (APFOne.TubeForm.tubeFormLinks 1) (packet (control b))))) ⟨0,0,0⟩ ⟨0,0,0⟩))
      = if b then 4 else 12 := by
  cases b <;> exact ⟨by decide +kernel, by decide +kernel⟩

end APFOne.WriterGaugeThm
