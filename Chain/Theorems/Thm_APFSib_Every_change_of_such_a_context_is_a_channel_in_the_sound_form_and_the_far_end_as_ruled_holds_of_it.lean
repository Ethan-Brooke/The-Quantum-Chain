/-
name: APFSib_Every_change_of_such_a_context_is_a_channel_in_the_sound_form_and_the_far_end_as_ruled_holds_of_it
title: Every change of such a context is a channel in the sound form and the far end as ruled holds of it
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, carried on the author's word of 24 December, 18:11 ("land all that should go in"), after the Auditor passed it as a companion. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The far end is the one ruled on the tree, asked of this fragment.
 Proved here: every_change_is_a_channel, the_far_end.
note: Sib 700, passed by Auditor 335. It is said of the states that the context can test, those from which a hold of its own leaves every output marked, and of states of one density, with merging and repetition allowed. The clauses on trials under a rule of the book are left out. A companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world: record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheChangesOfTheFragmentOfAContextOfTheClass
import Theorems.Thm_APFSib_Every_channel_is_approached_by_a_change_made_of_the_own_runs_of_any_context_with_the_common_knock_and_in_one_piece_on_every_state_at_once
import Theorems.Thm_APFSib_The_states_and_questions_of_any_context_with_the_common_knock_and_in_one_piece_have_a_sound_form_in_densities_and_effects
import Theorems.Thm_APFSib_K5_holds_on_every_context_with_the_common_knock_and_in_one_piece_of_two_rings_or_more_for_every_event_of_its_own_runs_beside_a_reference_of_any_size
import Definitions.Def_APFSib_QuestionsAndMeasurementsAndChangesMadeOfAContextsOwnRuns
import Definitions.Def_APFSib_TheFragmentOfAContextOfTheClassAndItsSoundForm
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

section one

variable (hn : 0 < n) (c : InClass F) (he : 0 < eps) {t : Outs n → List (Hold n)} (ht : ∀ o, Tests (t o) o)

theorem every_change_is_a_channel : APFTarget.ProcessRep (sound T hn c he) (changes T hn c he) := fun p => by
  obtain ⟨r, K, h1, h2⟩ := APFBuilder.AddedUp.every_change_is_a_channel eps he _ T.ok (p.read hn c he T.ok)
  refine ⟨r, K, h1, fun G => ?_⟩
  refine Eq.trans ?_ (h2 G.kept)
  show densityOf (made p.E G.1) = rho (endsKept (p.E.map words) G.kept.1)
  rw [densityOf, made_reads]; rfl

/-- **the far end, as ruled** -/
theorem the_far_end : APFTarget.StrongTargetAsRuled (fragment T hn c he) (changes T hn c he) := by
  obtain ⟨k₀, en⟩ := c.enough hn
  have meas : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, APFTarget.PosContraction (Es i)) → (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (M : Measurement eps T) (σ : Fin M.k ≃ Fin k), ∀ o, APFTarget.Near ε (asks M.N M.L (M.E o)) (Es (σ o)) := by
    intro k Es hp h1 ε hε
    obtain ⟨N, L, E, hN, hL, all, h⟩ := APFBuilder.AddedUp.every_measurement_is_approached eps he _ T.ok k Es (fun o => (pos_iff _).1 (hp o).1) h1 ε hε
    obtain ⟨M', q, ok, _, _, b⟩ := every_measurement_has_an_allowed_twin eps he T.lists T.ok en ⟨k, N, L, E, hN, hL, all⟩
    choose f hf using fun o => own_event (ok o)
    refine ⟨⟨M'.k, M'.N, M'.L, f, M'.hN, M'.hL, fun G => ?_⟩, finCongr q, fun o => APFSib.FewerMoves.near_eq ((back_goes _ _ (hf o)).trans (b o)) (near_of (h (Fin.cast q o)))⟩
    refine (Finset.sum_congr rfl fun o _ => ?_).trans (M'.all G.kept)
    rw [share_is he T M'.hN M'.hL, back_goes _ _ (hf o)]
    exact (APFBuilder.AddedUp.the_share_is_a_trace eps he _ T.ok M'.N M'.L M'.hN M'.hL _ G.kept).1.symm
  refine ⟨sound T hn c he, every_change_is_a_channel hn c he, ⟨?_, ?_, meas⟩, ?_⟩
  · intro B hB ε hε
    change Matrix (Fin n) (Fin n) ℂ at B
    obtain ⟨M, σ, h⟩ := meas 2 ![B, 1 - B] (fun i => by
      fin_cases i
      · exact hB
      · refine ⟨hB.2, ?_⟩
        have : (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - B) = B := by abel
        exact this.symm ▸ hB.1) (by simp) ε hε
    refine ⟨(fragment T hn c he).effectOf M (σ.symm 0), ?_⟩
    have := h (σ.symm 0)
    rw [σ.apply_symm_apply] at this
    exact this
  · intro ρ hρ ε hε
    obtain ⟨K, h⟩ := every_density_is_approached ρ ((pos_iff _).1 hρ.1) hρ.2 ε hε
    obtain ⟨G, hG⟩ := every_state_is_had hn c.knock c.onePiece K
    exact ⟨G, near_of fun a b => by show ‖densityOf G.1 a b - ρ a b‖ < ε; rw [hG]; exact h a b⟩
  · intro Q hQ ε hε
    change Matrix (Fin n) (Fin n) ℂ at Q
    obtain ⟨p, hp⟩ := every_channel_is_approached (T := T) (r := 1) hn c he (fun _ => Q) (by rw [Fin.sum_univ_one]; exact hQ) ε hε
    refine ⟨p, fun G => near_of fun a b => ?_⟩
    have := hp G a b
    rw [Fin.sum_univ_one] at this
    exact this

end one

end APFSib.ItsOwnStates
