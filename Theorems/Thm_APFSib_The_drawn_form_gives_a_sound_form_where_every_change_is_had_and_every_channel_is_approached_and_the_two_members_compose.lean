/-
name: APFSib_The_drawn_form_gives_a_sound_form_where_every_change_is_had_and_every_channel_is_approached_and_the_two_members_compose
title: The drawn form gives a sound form where every change is had and every channel is approached and the two members compose
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The fragment is made of the drawn form alone.
 Proved here: every_change_is_drawn, made_is_kept, the_sound_form, every_channel_is_approached, the_two_members_compose.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheFragmentMadeOfTheDrawnFormAndItsTwoMembersTogether
import Theorems.Thm_APFSib_Every_state_and_every_measurement_of_the_drawn_form_is_had_from_families_and_events_of_crossings_and_two_states_kept_apart_go_together
import Theorems.Thm_APFSib_K5_holds_in_lines_crossed_where_what_an_event_does_beside_a_reference_is_one_map_keeps_what_is_positive_and_returns_a_share_of_whole_bills_that_is_a_trace
import Definitions.Def_APFSib_StatesQuestionsMeasurementsAndChangesMadeOfCrossings
import Definitions.Def_APFSib_AnEventOfMergedRunsAndWhatItReturnsBesideAReferenceAndK5InLinesCrossed

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant APFSib.DrawnOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open scoped ComplexOrder

variable {m n : ℕ} {eps : ℝ}

section

variable {T : Outs n → DataRun n} (hT : MarksAll T)

include hT in
theorem every_change_is_drawn (he : 0 < eps) (p : APFBuilder.AddedUp.Change eps (testsOf T)) :
    ∃ p' : Change eps T, ∀ F : KeptApart n, densityOf (made p'.E F.1) = rho (endsKept p.E (readState F).1) := by
  have ht := they_test hT
  obtain ⟨E', h⟩ := event_twin p.E
  let p' : Change eps T := ⟨p.N, p.L, E', p.hN, p.hL, fun F => (share_twin hT he p.hN p.hL h F).trans (p.all (readState F))⟩
  refine ⟨p', fun F => ?_⟩
  have a := (a_change_carries_states_on p.N p.L p.hN p.hL (E'.map words) ((APFBuilder.AddedUp.the_bills_say eps he _ ht p.N p.L p.hN p.hL _).2.1 (p'.read hT).all) (readState F)).2
  have b := (a_change_carries_states_on p.N p.L p.hN p.hL p.E ((APFBuilder.AddedUp.the_bills_say eps he _ ht p.N p.L p.hN p.hL p.E).2.1 p.all) (readState F)).2
  rw [densityOf, made_eq]
  exact a.trans ((by rw [act_goes_by_the_numbers p.N p.L h] : actOf p.N p.L (E'.map words) (rho (readState F).1) = actOf p.N p.L p.E (rho (readState F).1)).trans b.symm)

include hT in
theorem made_is_kept (he : 0 < eps) (p : Change eps T) (F : KeptApart n) : ∃ P ∈ made p.E F.1, number P ≠ 0 := by
  obtain ⟨P, hP, h⟩ := (a_change_carries_states_on p.N p.L p.hN p.hL (p.E.map words) ((APFBuilder.AddedUp.the_bills_say eps he _ (they_test hT) p.N p.L p.hN p.hL _).2.1 (p.read hT).all) (readState F)).1
  rw [show endsKept (p.E.map words) (readState F).1 = (made p.E F.1).map (List.map data) from (made_eq _ _).symm] at hP
  obtain ⟨P', hP', rfl⟩ := List.mem_map.1 hP
  exact ⟨P', hP', h⟩

end

theorem the_sound_form (he : 0 < eps) {T : Outs n → DataRun n} (hT : MarksAll T) : APFTarget.ComplexSoundTarget (drawnFragment eps he T hT) (Matrix (Fin n) (Fin n) ℂ) :=
  ⟨⟨drawnSound eps he T hT, AlgHom.id ℝ _, fun _ _ h => h, fun _ => ⟨_, rfl⟩, fun a => ⟨Complex.I • a, rfl⟩⟩⟩

theorem every_channel_is_approached (he : 0 < eps) {T : Outs n → DataRun n} (hT : MarksAll T) {r : ℕ} (K : Fin r → Matrix (Fin n) (Fin n) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Change eps T, ∀ F : KeptApart n, ∀ a b, ‖densityOf (made p.E F.1) a b - (∑ i, K i * densityOf F.1 * (K i)ᴴ) a b‖ < ε := by
  obtain ⟨p, hp⟩ := APFBuilder.AddedUp.every_channel_is_approached eps he _ (they_test hT) K hK ε hε
  obtain ⟨p', h⟩ := every_change_is_drawn hT he p
  exact ⟨p', fun F a b => by rw [h F]; exact hp (readState F) a b⟩

section

variable (he : 0 < eps) (T : ∀ g : ℕ, Outs g → DataRun g) (hT : ∀ g, MarksAll (T g))

theorem the_two_members_compose (m n : ℕ) : ∃ R : APFTarget.CompositeRep (drawnTogether he T hT m n), APFTarget.KTensor R :=
  ⟨{ RA := drawnSound eps he (T m) (hT m), RB := drawnSound eps he (T n) (hT n), RAB := drawnSound eps he (T (m * n)) (hT (m * n)),
     V := frame m n, isometry := frame_facts.1,
     product_effects := fun q q' => by
      have a : asks (q.N * q'.N) (q.L * q'.L) (both' q.E q'.E) = backOf (q.N * q'.N) (q.L * q'.L) (eventOfBoth (q.E.map words) (q'.E.map words)) := (asks_eq _ _ _).trans (backOf_goes _ _ (both_numbers q.E q'.E))
      have b := (backOf_both q.N q.L q'.N q'.L (q.E.map words) (q'.E.map words)).trans (frame_facts.2.2 _ _)
      rw [← asks_eq, ← asks_eq] at b
      exact a.trans b }, frame_facts.2.1⟩

end

end APFSib.Lines
