/-
name: APFSib_Every_channel_is_approached_by_a_change_made_of_the_own_runs_of_any_context_with_the_common_knock_and_in_one_piece_on_every_state_at_once
title: Every channel is approached by a change made of the own runs of any context with the common knock and in one piece on every state at once
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 Changes are made of the context's own runs, merged and kept apart.
 Proved here: share_by_any, any_state, own_event, back_goes, ends_go, every_channel_is_approached.
note: Sib 700, passed by Auditor 335. It is said of the states that the context can test, those from which a hold of its own leaves every output marked, and of states of one density, with merging and repetition allowed. The clauses on trials under a rule of the book are left out. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_QuestionsAndMeasurementsAndChangesMadeOfAContextsOwnRuns
import Theorems.Thm_APFSib_K5_holds_on_every_context_with_the_common_knock_and_in_one_piece_of_two_rings_or_more_for_every_event_of_its_own_runs_beside_a_reference_of_any_size
import Definitions.Def_APFSib_AnEventOfAContextsOwnRunsBesideAReferenceAndK5ForAContextOfTheClass

set_option autoImplicit false

namespace APFSib.ItsOwnStates

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike through

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled the_two_members_compose shares_of_each_multiply

open APFSib.EveryContext APFSib.AnyContext

open APFSib.DrawnOccupant (DataRun Settled' data testsOf they_test MarksAll settled_by_the_readings)

open APFSib.StandsFor (Own nothing words one_matrix own_of own_family words_there nothing_num sum_times one_effect effect_herm rests_goes_with_effects)

open scoped ComplexOrder

variable {m n : ℕ} {F : Context n} {eps : ℝ} {T : Tests' F}

/-- a share goes by the trace, so it is the same by any tests -/
theorem share_by_any (he : 0 < eps) {t : Outs n → List (Hold n)} (ht : ∀ o, Tests (t o) o) {N L : ℕ} (hN : 1 ≤ N) (hL : 1 ≤ L) (E : List (List (Own F))) (G : State F) :
    shareOf eps T N L E G.1 = APFBuilder.AddedUp.share eps t N L (E.map words) G.kept.1 :=
  (share_is he T hN hL E G).trans (APFBuilder.AddedUp.the_share_is_a_trace eps he t ht N L hN hL _ G.kept).1.symm

/-- in the class, what is so of every state that it can test is so of every state -/
theorem any_state (hn : 0 < n) (c : InClass F) (he : 0 < eps) {t : Outs n → List (Hold n)} (ht : ∀ o, Tests (t o) o) (K : Kept n) :
    ∃ G : State F, ∀ {N L : ℕ}, 1 ≤ N → 1 ≤ L → ∀ E : List (List (Own F)), shareOf eps T N L E G.1 = APFBuilder.AddedUp.share eps t N L (E.map words) K.1 := by
  obtain ⟨G, hG⟩ := every_state_is_had hn c.knock c.onePiece K
  exact ⟨G, fun hN hL E => by rw [share_is he T hN hL, hG]; exact (APFBuilder.AddedUp.the_share_is_a_trace eps he t ht _ _ hN hL _ K).1.symm⟩

section one

variable (hn : 0 < n) (c : InClass F) (he : 0 < eps) {t : Outs n → List (Hold n)} (ht : ∀ o, Tests (t o) o)

theorem own_event {E : Event n} (h : ThereEv (holdsIn F) E) : ∃ E' : List (List (Own F)), (E'.map words).map runNum = E.map runNum := by
  induction E with
  | nil => exact ⟨[], rfl⟩
  | cons S E ih =>
    obtain ⟨E', e⟩ := ih fun S' hS' => h S' (List.mem_cons_of_mem _ hS')
    obtain ⟨S', e'⟩ := own_family (h S (by simp))
    exact ⟨S' :: E', by rw [List.map_cons, List.map_cons, List.map_cons, e, runNum, runNum, e']⟩

theorem back_goes (N L : ℕ) {E E' : Event n} (h : E.map runNum = E'.map runNum) : backOf N L E = backOf N L E' := by
  have a : ∀ E : Event n, E.map (fun S => (runNum S)ᴴ * runNum S) = (E.map runNum).map fun M => Mᴴ * M := fun E => by rw [List.map_map]; rfl
  rw [backOf, backOf, a, a, h]

theorem ends_go {E E' : Event n} (h : E.map runNum = E'.map runNum) (K : List (List (Outs n))) : rho (endsKept E K) = rho (endsKept E' K) := by
  have a : ∀ E : Event n, E.map (fun S => runNum S * outerOf K * (runNum S)ᴴ) = (E.map runNum).map fun M => M * outerOf K * Mᴴ := fun E => by rw [List.map_map]; rfl
  rw [rho, rho, outerOf_ends, outerOf_ends, a, a, h]

include hn c he in
/-- **every channel is approached** by a change of the context's own, on every state at once -/
theorem every_channel_is_approached {r : ℕ} (K : Fin r → Matrix (Fin n) (Fin n) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Change eps T, ∀ G : State F, ∀ a b, ‖densityOf (made p.E G.1) a b - (∑ i, K i * densityOf G.1 * (K i)ᴴ) a b‖ < ε := by
  obtain ⟨k, en⟩ := c.enough hn
  obtain ⟨p, ok, h⟩ := every_channel_is_approached_with_fewer_moves eps he T.lists T.ok en K hK ε hε
  obtain ⟨E', e⟩ := own_event ok
  refine ⟨⟨p.N, p.L, E', p.hN, p.hL, fun G => ?_⟩, fun G a b => ?_⟩
  · rw [share_is he T p.hN p.hL, back_goes _ _ e]
    exact (APFBuilder.AddedUp.the_share_is_a_trace eps he _ T.ok p.N p.L p.hN p.hL _ G.kept).1.symm.trans (p.all G.kept)
  · have d : densityOf (made E' G.1) = rho (endsKept p.E G.kept.1) := by rw [densityOf, made_reads]; exact ends_go e _
    show ‖densityOf (made E' G.1) a b - _‖ < ε
    rw [d]; exact h G.kept a b

end one

end APFSib.ItsOwnStates
