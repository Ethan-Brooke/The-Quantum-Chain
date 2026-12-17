/-
APF Foundation Ledger — private research, Seeker 230
name: APFSeeker_the_original_product_enters_the_held_tallies_at_the_first_tick_but_not_before
title: The raw products fail the literal parity test but the first spatial tick enters the exact held representation for every link setting
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 562 and 564, APFOccupant.AnyRings, APFSib.Links and Seeker 228.
statement: The raw products fail the literal parity test but the first spatial tick enters the exact held representation for every link setting. The links and product preparations are supplied.
note: No lane. No claim that the ring families are installed, that the stored marks supply them or that a counted premise is discharged.
-/
import Theorems.Thm_APFSeeker_on_both_ways_every_list_of_shared_link_ticks_reads_as_the_original_field
import Theorems.Thm_APFSeeker_the_matching_fifth_key_detects_the_quarter_on_either_two_table_product
import Theorems.Thm_APFSib_the_family_at_a_point_its_tally_and_counts_are_the_only_readings_that_add_over_members_and_a_family_of_N_members_holds_just_the_numbers_with_parts_of_Ns_parity_from_minus_N_to_N

set_option autoImplicit false

namespace Seeker.Held230

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid
open APFSib.Links APFOne.Quarter

open APFOne.FirstPairRecord (rawJoint)
open APFOne.TicksBeforePair (site)
open Seeker.Tube038 (T)
open Seeker.Coupling (twiceQ)

theorem noLaunch (b : Bool) :
    ¬ ∃ f : Store, field f = onlyAtJ site site (rawJoint b) := by
  intro h
  have t := (cellRange _).mp (((exactImage _).mp h site site).1)
  rw [onlyAtJ, if_pos ⟨rfl,rfl⟩] at t
  revert t
  cases b <;> decide

private theorem atRelay (b : Bool) (p q : V3) :
    (∃ a, view a = MarkWorld.relay (onlyAtJ site site (rawJoint b) p q).1) ∧
    (∃ a, view a = MarkWorld.relay (onlyAtJ site site (rawJoint b) p q).2) := by
  rw [cellRange, cellRange, onlyAtJ]
  split <;> cases b <;> decide

theorem enter (L : LinksQ) (b : Bool) :
    ∃ f, field f = tickSecondThrough 1 (L 1) (onlyAtJ site site (rawJoint b)) := by
  choose a ha using fun p q => (atRelay b p q).1
  choose c hc using fun p q => (atRelay b p q).2
  let joinR (g : V3 → V3 → Cell) (p q : V3) : Cell :=
    let r := MarkGrid.behind 1 q
    ((carry (L 1 r) (g p r)).1, (carry (-(L 1 q)) (g p (MarkGrid.ahead 1 q))).2)
  have eq (g : V3 → V3 → Cell) (p q : V3) :
      view (joinR g p q) = trueFrom
        (iPow (L 1 (MarkGrid.behind 1 q)) (view (g p (MarkGrid.behind 1 q))))
        (iPow (-(L 1 q)) (view (g p (MarkGrid.ahead 1 q)))) := by
    rw [← carryView,← carryView]
    rfl
  refine ⟨fun p q => (joinR a p q,joinR c p q), ?_⟩
  funext p q
  change (view (joinR a p q),view (joinR c p q)) = _
  rw [eq,eq,ha,ha,hc,hc]
  rfl

theorem throughFive (L : LinksQ) (b : Bool) (f : Store)
    (hf : field f = tickSecondThrough 1 (L 1) (onlyAtJ site site (rawJoint b))) :
    field (run L lastFive f) = twiceQ L (onlyAtJ site site (rawJoint b)) := by
  rw [allTicks,hf]
  rfl

/-- The two headings need not have the same list length. -/
theorem unequalLengths :
    let u : Num4 := ⟨1,1,0,0⟩
    (∃ a, view a = u) ∧ ¬ ∃ g : APFOne.FamilyAtAPoint.Family,
      APFSib.UnitWays.numT (APFOne.FamilyAtAPoint.tallyOf g) = u := by
  dsimp only
  rw [cellRange, APFSib.TheFamilyAtAPoint.so_a_four_part_whole_number_is_the_number_of_some_family_exactly_when_its_parts_are_all_odd_or_all_even]
  decide

end Seeker.Held230
