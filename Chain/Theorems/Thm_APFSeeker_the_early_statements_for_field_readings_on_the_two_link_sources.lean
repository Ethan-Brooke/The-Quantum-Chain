/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_the_early_statements_for_field_readings_on_the_two_link_sources
title: Early in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Early144.lean and its original source and build records.
statement: The same typed stem is executed in the re-expressed room. Its actual four-tick cut predicts admission of the unchanged full upper-side word.
-/
import Theorems.Thm_APFSeeker_the_field_frame_statements_for_field_readings_on_the_two_link_sources
import Theorems.Thm_APFSeeker_the_upstream_statements_for_field_readings_on_the_two_link_sources

set_option autoImplicit false

namespace Seeker.Early144

open APFOne APFOne.Quarter APFPaper1.Continuation APFPaper6.TurnRule3

open Seeker.FieldFrame144 (aligned component)

open Seeker.Upstream144 (point4 stem)

private theorem anchoredTable (c rev : Bool) :
    FieldFrame144.path (Sides143.table c rev) = 0 := by
  cases c
  · exact FieldFrame144.anchored _
  · exact FieldFrame144.anchored _

/-- Measured relative to the specified transport path, the phase agreement
    distinguishes these two actual four-tick fields in every first-way frame. -/
theorem detects (g : V3 → ZMod 4) (c rev : Bool) (k : Fin 2) :
    let L := Sides143.table c rev
    let F := (point4 L k).1.1.2
    aligned (turnLinksAll g L) (turnWay true g F) ↔ c = true := by
  intro L F
  rw [FieldFrame144.covariant]
  unfold aligned
  rw [anchoredTable,APFSib.Links.iPow_zero]
  obtain ⟨leftVal,rightVal⟩ := Upstream144.values c rev k
  change APFPaper6.MarkWorld.partOn true (F Upstream144.left APFOne.TicksBeforePair.site).2 =
    APFPaper6.MarkWorld.partOn true (F Upstream144.right APFOne.TicksBeforePair.site).2 ↔ _
  dsimp only [F,L]
  rw [leftVal,rightVal]
  cases c <;> cases rev <;> decide

/-- The same typed stem is executed in the re-expressed room. Its actual
    four-tick cut predicts admission of the unchanged full upper-side word. -/
theorem trial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (budget : 5 ≤ cap C gTwo)
    (b c rev : Bool) (k : Fin 2) (g : V3 → ZMod 4) :
    let L := Sides143.table c rev
    let x := Trial143.launch L b
    let s := point4 L k
    let x' := gaugeQO true g x
    let s' := gaugeQO true g s
    HeldGrid138.OriginalRun C hr b k ∧ Executes stepQO (stem k) x' s' ∧
    InClassQO C gTwo x' ⟨Trial142.context 4,stem k⟩ ∧
    (∀ ε : NNReal, ε * calibration gTwo (OccupiedFlight.charge (stem k)) = 3*ε) ∧
    (InClassQO C gTwo x' ⟨gTwo,Word143.full k true⟩ ↔ aligned s'.1.2.1 s'.1.1.2) := by
  intro L x s x' s'
  obtain ⟨orig,ran,_,cost,adm,_⟩ := Upstream144.named C hc hr budget b c rev k
  have transported := (a_word_of_the_quarter_turn_one_world_runs_after_a_turn_exactly_as_it_ran
    true g (stem k) x s').mpr ⟨s,rfl,ran⟩
  have links : s.1.2.1 = L := congrArg Prod.fst (Origin142.keepsLinks (stem k) ran)
  refine ⟨orig,transported,(what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn
    C true g _ x _).mpr adm,cost,?_⟩
  change InClassQO C gTwo (gaugeQO true g x) _ ↔
    aligned (turnLinksAll g s.1.2.1) (turnWay true g s.1.1.2)
  rw [links,what_can_follow_in_the_quarter_turn_one_world_is_unchanged_by_a_turn]
  exact (Sides143.upperIff C hc hr budget b k c rev).trans (detects g c rev k).symm

end Seeker.Early144
