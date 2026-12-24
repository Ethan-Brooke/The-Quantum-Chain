/-
name: APFSib_The_closing_theorem_holds_in_lines_crossed_and_its_six_items_hold_together_on_one_choice_of_tests
title: The closing theorem holds in lines crossed and its six items hold together on one choice of tests
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The far end, the changes as channels, and the two members, on the fragment of the drawn form. A share is a share of whole bills.
 Proved here: every_change_is_a_channel, the_far_end, the_closing_theorem_in_lines, the_six_in_lines.
note: The scope, in the words the author approved (record 283, Auditor 328): "We work in one example. At each occupied width we start Spencer-Brown's eight-mark modulators settled, with a reference ring beside the data rings and two wired movers. We cross selected lines in four stages per line, settling after each stage. A whole action acts on the full form. To act on the data we use completed lists that bring the reference back to its initial reading from every settled start. We read gates 3 and 7 against the reference. Every data action we use is available in this way. For a fixed start the resulting data determine every settled mark, including those of the reference and the movers. We apply the book rule once to a completed action. In this example we assign that action no record. From an empty book it is available and leaves the book empty. A positive draw leaves the rings alone and uses its listed record. We count each distinct output drawn anywhere in the whole history once, at ε. We keep the original B06 occupant, the entire task, the original joint protocol and its admission, the capacity bound, and the stated family score. A continuation must execute from the reached state and fit together with what was already spent. This says how the example is built. We make no claim about who chooses the lines, what an outside controller records or costs, or what may be seen during a crossing. Record 193 remains for the broader claim about holds of a context." That a completed action is assigned no record is a choice of the example, and is not derived from B06 (Auditor 328A). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_WhatTheClosingTheoremSaysOfTheDrawnFormInLinesCrossed
import Theorems.Thm_APFSib_Every_state_and_every_measurement_of_the_drawn_form_is_had_from_families_and_events_of_crossings_and_two_states_kept_apart_go_together
import Theorems.Thm_APFSib_The_drawn_form_gives_a_sound_form_where_every_change_is_had_and_every_channel_is_approached_and_the_two_members_compose
import Theorems.Thm_APFSib_K5_holds_in_lines_crossed_where_what_an_event_does_beside_a_reference_is_one_map_keeps_what_is_positive_and_returns_a_share_of_whole_bills_that_is_a_trace
import Definitions.Def_APFSib_StatesQuestionsMeasurementsAndChangesMadeOfCrossings
import Definitions.Def_APFSib_TheFragmentMadeOfTheDrawnFormAndItsTwoMembersTogether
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

theorem every_change_is_a_channel (he : 0 < eps) {T : Outs n → DataRun n} (hT : MarksAll T) : APFTarget.ProcessRep (drawnSound eps he T hT) (drawnChanges eps he T hT) := fun p => by
  obtain ⟨r, K, h1, h2⟩ := APFBuilder.AddedUp.every_change_is_a_channel eps he _ (they_test hT) (p.read hT)
  refine ⟨r, K, h1, fun F => ?_⟩
  refine Eq.trans ?_ (h2 (readState F))
  show densityOf (made p.E F.1) = rho (endsKept (p.E.map words) (readState F).1)
  rw [densityOf, made_eq]; rfl

/-- **the far end, as ruled,** on the drawn form -/
theorem the_far_end (he : 0 < eps) {T : Outs n → DataRun n} (hT : MarksAll T) : APFTarget.StrongTargetAsRuled (drawnFragment eps he T hT) (drawnChanges eps he T hT) := by
  have meas : ∀ (k : ℕ) (Es : Fin k → Matrix (Fin n) (Fin n) ℂ), (∀ i, APFTarget.PosContraction (Es i)) → (∑ i, Es i) = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (M : Measurement eps T) (σ : Fin M.k ≃ Fin k), ∀ o, APFTarget.Near ε (asks M.N M.L (M.E o)) (Es (σ o)) := by
    intro k Es hp h1 ε hε
    obtain ⟨N, L, E, hN, hL, all, h⟩ := APFBuilder.AddedUp.every_measurement_is_approached eps he _ (they_test hT) k Es (fun o => (pos_iff _).1 (hp o).1) h1 ε hε
    obtain ⟨M', c, _, _, b⟩ := every_measurement_is_drawn hT he ⟨k, N, L, E, hN, hL, all⟩
    exact ⟨M', finCongr c, fun o => APFSib.FewerMoves.near_eq (b o) (near_of (h (Fin.cast c o)))⟩
  refine ⟨drawnSound eps he T hT, every_change_is_a_channel he hT, ⟨?_, ?_, meas⟩, ?_⟩
  · intro B hB ε hε
    change Matrix (Fin n) (Fin n) ℂ at B
    obtain ⟨M, σ, h⟩ := meas 2 ![B, 1 - B] (fun i => by
      fin_cases i
      · exact hB
      · refine ⟨hB.2, ?_⟩
        have : (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - B) = B := by abel
        exact this.symm ▸ hB.1) (by simp) ε hε
    refine ⟨(drawnFragment eps he T hT).effectOf M (σ.symm 0), ?_⟩
    have := h (σ.symm 0)
    rw [σ.apply_symm_apply] at this
    exact this
  · intro ρ hρ ε hε
    obtain ⟨F, h⟩ := every_density_is_approached ρ ((pos_iff _).1 hρ.1) hρ.2 ε hε
    obtain ⟨F', rfl⟩ := every_state_is_read F
    exact ⟨F', near_of h⟩
  · intro Q hQ ε hε
    change Matrix (Fin n) (Fin n) ℂ at Q
    obtain ⟨p, hp⟩ := every_channel_is_approached (r := 1) he hT (fun _ => Q) (by rw [Fin.sum_univ_one]; exact hQ) ε hε
    refine ⟨p, fun F => near_of fun a b => ?_⟩
    have := hp F a b
    rw [Fin.sum_univ_one] at this
    exact this

theorem the_closing_theorem_in_lines (he : 0 < eps) {C : ℕ → ℝ} (hC : ∀ g : ℕ, eps * (2 * g) ≤ C g) (T : ∀ g : ℕ, Outs g → DataRun g) (hT : ∀ g, MarksAll (T g)) : Closing eps he C T hT := by
  let ru : APFBuilder.AnyRule.AfterARecord := ⟨fun _ _ _ => True, fun s _ _ => s, fun s _ _ => s, fun _ _ => trivial, fun _ _ => rfl⟩
  obtain ⟨_, a, _, b, c, _⟩ :=
    APFSib.TheMoverDrawn.the_closing_theorem_by_crossings ⟨eps, he.le⟩ (fun g => ⟨eps, he.le⟩ * (2 * g : ℕ)) (fun g => le_rfl) he (fun g => testsOf (T g)) (fun g => they_test (hT g))
  refine ⟨fun n => ⟨data_reads_anything, fun e x u => ⟨fun ρ => by obtain ⟨K, g⟩ := a_trial_goes ρ [u, T n (data e)] x; exact ⟨_, g⟩, bill_of_a_trial [u, T n (data e)] x, fun w => (no_bill_is_more he.le _).trans (hC n)⟩⟩,
    fun n => ⟨fun M => by obtain ⟨X, rfl⟩ := (a n).1 M; exact ⟨up n X, read_up X⟩, lost he (hT n) (a n).2⟩, fun n => the_sound_form he (hT n),
    fun m n => ⟨the_two_members_compose he T hT m n, fun q q' F G => ?_⟩, fun n => ⟨fun q => ?_, every_change_is_a_channel he (hT n), the_far_end he (hT n)⟩,
    fun n r K hK ε hε => every_channel_is_approached he (hT n) K hK ε hε⟩
  · have := (b m n).2 (q.read (hT m)) (q'.read (hT n)) (readState F) (readState G)
    rw [share_read (hT m), share_read (hT n)]
    refine Eq.trans ?_ this
    rw [share_twin (hT _) he (Nat.mul_pos q.hN q'.hN) (Nat.mul_pos q.hL q'.hL) (both_numbers q.E q'.E) ⟨pairKept F.1 G.1, pair_is_kept F G⟩]
    exact congrArg _ (pairKept_eq F.1 G.1)
  · rw [act_eq]; exact (c n).1 (q.read (hT n))

/-- **The six together,** with nothing left to suppose but a cost above nought and room for a full bill. Tests that mark every output are themselves runs of crossings -/
theorem the_six_in_lines (he : 0 < eps) {C : ℕ → ℝ} (hC : ∀ g : ℕ, eps * (2 * g) ≤ C g) :
    ∃ (T : ∀ g : ℕ, Outs g → DataRun g) (hT : ∀ g, MarksAll (T g)),
      (∀ n : ℕ, K1 (n := n) eps (C n) (T n)) ∧ (∀ n : ℕ, 2 ≤ n → K2 eps (C n) (T n) ∧ K3 eps (T n)) ∧
      (∀ m n : ℕ, 2 ≤ m → 2 ≤ n → K4 m n eps (C (m * n)) (T m) (T n) (T (m * n))) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ N L : ℕ, 1 ≤ N → 1 ≤ L → ∀ E : Ev n, K5 n eps T N L E) ∧ Closing eps he C T hT := by
  choose T hT using fun g : ℕ => such_tests_are_drawn (n := g)
  exact ⟨T, hT, fun n => K1_in_lines he (hC n) (hT n), fun n hn => ⟨K2_in_lines he (hC n) hn (hT n), K3_in_lines he hn (hT n)⟩,
    fun m n hm hn => K4_in_lines he hm hn (hC (m * n)) (hT m) (hT n) (hT (m * n)), fun n hn N L hN hL E => K5_in_lines he hn T hT N L hN hL E, the_closing_theorem_in_lines he hC T hT⟩

end APFSib.Lines
