/-
name: APFSib_Every_state_and_every_measurement_of_the_drawn_form_is_had_from_families_and_events_of_crossings_and_two_states_kept_apart_go_together
title: Every state and every measurement of the drawn form is had from families and events of crossings and two states kept apart go together
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 A state is families of settled forms kept apart. A question is an event that returns no more than its reference on any state.
 Proved here: own_number, shareOf_eq, every_state_is_read, event_twin, backOf_goes, made_eq, share_read, share_twin, every_measurement_is_drawn, pairForm_is, pairKept_eq, both_numbers, pair_is_kept.
note: Research, carried under record 196. It stands under no end by itself. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_StatesQuestionsMeasurementsAndChangesMadeOfCrossings
import Theorems.Thm_APFSib_K5_holds_in_lines_crossed_where_what_an_event_does_beside_a_reference_is_one_map_keeps_what_is_positive_and_returns_a_share_of_whole_bills_that_is_a_trace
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

theorem own_number {T : Outs n → DataRun n} (hT : MarksAll T) (S : List (DataRun n)) (P : Fam n) : own eps T S P = eps * twoEnded (number P) (number P) ((num S)ᴴ * num S) := by
  rw [own_eq, APFBuilder.AddedUp.ownScore_eq eps _ (they_test hT), ← num_eq]; rfl

theorem shareOf_eq {T : Outs n → DataRun n} (hT : MarksAll T) (N L : ℕ) (E : Ev n) (F : List (Fam n)) :
    shareOf eps T N L E F = APFBuilder.AddedUp.share eps (testsOf T) N L (E.map words) (F.map (List.map data)) := by
  have a : ∀ S : List (DataRun n), (F.map fun P => own eps T S P).sum = APFBuilder.AddedUp.paid eps (testsOf T) (words S) (F.map (List.map data)) := fun S => by
    rw [APFBuilder.AddedUp.paid, List.map_map]; congr 1; exact List.map_congr_left fun P _ => own_eq T S P
  have b : (F.map fun P => own eps T (List.replicate L nothing) P).sum = APFBuilder.AddedUp.paid eps (testsOf T) (reference n L) (F.map (List.map data)) := by
    rw [APFBuilder.AddedUp.paid, List.map_map]; congr 1; exact List.map_congr_left fun P _ => own_nothing hT L P
  rw [shareOf, APFBuilder.AddedUp.share, b, List.map_map]; congr 2; exact List.map_congr_left fun S _ => a S

theorem every_state_is_read (F : Kept n) : ∃ F' : KeptApart n, readState F' = F := by
  choose g hg using fun P : List (Outs n) => read_off P
  obtain ⟨F, P, hP, h⟩ := F
  have e : (F.map g).map (List.map data) = F := by rw [List.map_map]; exact (List.map_congr_left fun P _ => hg P).trans (List.map_id _)
  exact ⟨⟨F.map g, g P, List.mem_map_of_mem hP, by rw [number, hg]; exact h⟩, Subtype.ext e⟩

theorem event_twin (E : Event n) : ∃ E' : Ev n, (E'.map words).map APFSib.K2OnTheOccupant.runNum = E.map APFSib.K2OnTheOccupant.runNum := by
  induction E with
  | nil => exact ⟨[], rfl⟩
  | cons S E ih =>
    obtain ⟨E', h⟩ := ih
    obtain ⟨S', h'⟩ := twin S
    exact ⟨S' :: E', by rw [List.map_cons, List.map_cons, h, ← num_eq, (twin_num h').1]; rfl⟩

theorem backOf_goes (N L : ℕ) {E E' : Event n} (h : E.map APFSib.K2OnTheOccupant.runNum = E'.map APFSib.K2OnTheOccupant.runNum) : backOf N L E = backOf N L E' := by
  have c : ∀ E : Event n, E.map (fun S => (APFSib.K2OnTheOccupant.runNum S)ᴴ * APFSib.K2OnTheOccupant.runNum S) = (E.map APFSib.K2OnTheOccupant.runNum).map fun M => Mᴴ * M := fun E => by rw [List.map_map]; rfl
  rw [backOf, backOf, c, c, h]

theorem made_eq (E : Ev n) (F : List (Fam n)) : (made E F).map (List.map data) = endsKept (E.map words) (F.map (List.map data)) := by
  simp only [made, endsKept, List.map_flatMap, List.flatMap_map, List.map_map]
  exact List.flatMap_congr fun P _ => List.map_congr_left fun S _ => data_after S P

theorem share_read {T : Outs n → DataRun n} (hT : MarksAll T) (N L : ℕ) (E : Ev n) (F : KeptApart n) :
    shareOf eps T N L E F.1 = APFBuilder.AddedUp.share eps (testsOf T) N L (E.map words) (readState F).1 := shareOf_eq hT N L E F.1

section

variable {T : Outs n → DataRun n} (hT : MarksAll T)

include hT in
/-- an event of ring moves has an event of crossings with the same share on every state -/
theorem share_twin (he : 0 < eps) {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) {E : Event n} {E' : Ev n} (h : (E'.map words).map APFSib.K2OnTheOccupant.runNum = E.map APFSib.K2OnTheOccupant.runNum) (F : KeptApart n) :
    shareOf eps T N L E' F.1 = APFBuilder.AddedUp.share eps (testsOf T) N L E (readState F).1 := by
  have ht := they_test hT
  rw [share_read hT, (APFBuilder.AddedUp.the_share_is_a_trace eps he _ ht N L hN hL _ (readState F)).1, (APFBuilder.AddedUp.the_share_is_a_trace eps he _ ht N L hN hL _ (readState F)).1, backOf_goes N L h]

include hT in
theorem every_measurement_is_drawn (he : 0 < eps) (M : APFBuilder.AddedUp.Asked eps (testsOf T)) :
    ∃ (M' : Measurement eps T) (c : M'.k = M.k), M'.N = M.N ∧ M'.L = M.L ∧ ∀ o, asks M'.N M'.L (M'.E o) = backOf M.N M.L (M.E (Fin.cast c o)) := by
  choose f h using fun o => event_twin (M.E o)
  exact ⟨⟨M.k, M.N, M.L, f, M.hN, M.hL, fun F => (Finset.sum_congr rfl fun o _ => share_twin hT he M.hN M.hL (h o) F).trans (M.all (readState F))⟩, rfl, rfl, rfl,
    fun o => by rw [asks_eq]; exact backOf_goes _ _ (h o)⟩

end

theorem pairForm_is (x : Settled' m) (y : Settled' n) : Pair x y (pairForm x y) := data_restOf _

theorem pairKept_eq (F : List (Fam m)) (G : List (Fam n)) : (pairKept F G).map (List.map data) = pairsKept (F.map (List.map data)) (G.map (List.map data)) := by
  have one : ∀ (P : Fam m) (Q : Fam n), (pairFam P Q).map data = pairs (P.map data) (Q.map data) := fun P Q => by
    simp only [pairFam, pairs, List.map_flatMap, List.flatMap_map, List.map_map]
    exact List.flatMap_congr fun x _ => List.map_congr_left fun y _ => pairForm_is x y
  simp only [pairKept, pairsKept, List.map_flatMap, List.flatMap_map, List.map_map]
  exact List.flatMap_congr fun P _ => List.map_congr_left fun Q _ => one P Q

theorem both_numbers (E : Ev m) (E' : Ev n) : ((both' E E').map words).map APFSib.K2OnTheOccupant.runNum = (eventOfBoth (E.map words) (E'.map words)).map APFSib.K2OnTheOccupant.runNum := by
  have f1 : ∀ S : List (DataRun m), num (S.map (atFirst n)) = inFirst n (num S) := fun S => num_firsts (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun u _ => (⟨_, (first_there u).1⟩ : ∃ Uo : DataRun (m * n), AtFirst u Uo).choose_spec))
  have f2 : ∀ S : List (DataRun n), num (S.map (atSecond m)) = inSecond m (num S) := fun S => num_seconds (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun v _ => (⟨_, (second_there v).1⟩ : ∃ V : DataRun (m * n), AtSecond v V).choose_spec))
  simp only [both', eventOfBoth, List.map_flatMap, List.flatMap_map, List.map_map]
  refine List.flatMap_congr fun S _ => List.map_congr_left fun S' _ => ?_
  show APFSib.K2OnTheOccupant.runNum (words (andThen _ _)) = APFSib.K2OnTheOccupant.runNum (branchOfBoth (words S) (words S'))
  rw [← num_eq, num_andThen, f1, f2, branchOfBoth, runNum_through, runNum_firsts, runNum_seconds, ← num_eq, ← num_eq]
  simp [APFSib.K2OnTheOccupant.runNum, ract]

section

variable (he : 0 < eps) (T : ∀ g : ℕ, Outs g → DataRun g) (hT : ∀ g, MarksAll (T g))

/-- a state of each is a state of both, and a question of each a question of both -/
theorem pair_is_kept (F : KeptApart m) (G : KeptApart n) : ∃ P ∈ pairKept F.1 G.1, number P ≠ 0 := by
  obtain ⟨P, hP, h⟩ := (a_state_of_each_is_a_state_of_both (readState F) (readState G)).1
  rw [show pairsKept (readState F).1 (readState G).1 = (pairKept F.1 G.1).map (List.map data) from (pairKept_eq _ _).symm] at hP
  obtain ⟨P', hP', rfl⟩ := List.mem_map.1 hP
  exact ⟨P', hP', h⟩

end

end APFSib.Lines
