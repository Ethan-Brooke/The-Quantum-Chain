/-
name: APFSib_WhatTheClosingTheoremSaysOfTheDrawnFormInLinesCrossed
title: What the closing theorem says of the drawn form in lines crossed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: drawnChanges, Closing. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_StatesQuestionsMeasurementsAndChangesMadeOfCrossings
import Definitions.Def_APFSib_TheFragmentMadeOfTheDrawnFormAndItsTwoMembersTogether
import Definitions.Def_APFSib_AnEventOfMergedRunsAndWhatItReturnsBesideAReferenceAndK5InLinesCrossed
import Theorems.Thm_APFSib_Every_state_and_every_measurement_of_the_drawn_form_is_had_from_families_and_events_of_crossings_and_two_states_kept_apart_go_together
import Theorems.Thm_APFSib_The_drawn_form_gives_a_sound_form_where_every_change_is_had_and_every_channel_is_approached_and_the_two_members_compose
import Theorems.Thm_APFSib_K5_holds_in_lines_crossed_where_what_an_event_does_beside_a_reference_is_one_map_keeps_what_is_positive_and_returns_a_share_of_whole_bills_that_is_a_trace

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

/-- **its changes:** each family goes to the families the branches make of it -/
noncomputable def drawnChanges (eps : ℝ) (he : 0 < eps) (T : Outs n → DataRun n) (hT : MarksAll T) : APFTarget.Processes (drawnFragment eps he T hT) where
  Pr := Change eps T
  act p F := ⟨made p.E F.1, made_is_kept hT he p F⟩

/-- **The closing theorem, in lines crossed.** The items of Paper 5's Theorem 38.1, under the four readings of record 259, on the fragment of the drawn form, for members of every size -/
structure Closing (eps : ℝ) (he : 0 < eps) (C : ℕ → ℝ) (T : ∀ g : ℕ, Outs g → DataRun g) (hT : ∀ g, MarksAll (T g)) : Prop where
  /-- any reading is there, and any run and test from it is a trial that goes by any rule: an output drawn costs `ε`, and there is room for the bill and for what follows -/
  trials : ∀ n : ℕ, (∀ o : Outs n, ∃ x : Settled' n, data x = o) ∧ ∀ (e x : Settled' n) (u : DataRun n), (∀ ρ : Rule n, ∃ t, Goes ρ (trial [u, T n (data e)] x) (x, ∅) t) ∧
    billOf eps (trial [u, T n (data e)] x) = eps * (marks (crossed (T n (data e)).lines (crossed u.lines x))).card ∧ ∀ w, billOf eps (trial [u, T n (data e)] x ++ w) ≤ C n
  /-- the formal sums of runs map onto every complex matrix, and lose exactly the sums that nothing tells from nought -/
  readout : ∀ n : ℕ, Function.Surjective (reading n) ∧ ∀ X, reading n X = 0 ↔ X ∈ null eps (T n)
  /-- the complex sound form -/
  sound : ∀ n : ℕ, APFTarget.ComplexSoundTarget (drawnFragment eps he (T n) (hT n)) (Matrix (Fin n) (Fin n) ℂ)
  /-- two members compose by the whole tensor product, and on a state of each the share of both is the product of the shares -/
  members : ∀ m n : ℕ, (∃ R : APFTarget.CompositeRep (drawnTogether he T hT m n), APFTarget.KTensor R) ∧
    ∀ (q : Question eps (T m)) (q' : Question eps (T n)) (F : KeptApart m) (G : KeptApart n),
      shareOf eps (T (m * n)) (q.N * q'.N) (q.L * q'.L) (both' q.E q'.E) (pairKept F.1 G.1) = shareOf eps (T m) q.N q.L q.E F.1 * shareOf eps (T n) q'.N q'.L q'.E G.1
  /-- a question keeps what is positive positive beside every reference and raises no trace; a change is a channel; and states, measurements and channels are approached, as ruled -/
  far_end : ∀ n : ℕ, (∀ q : Question eps (T n), CompletelyPositive (act q.N q.L q.E) ∧ ∀ R : Matrix (Fin n) (Fin n) ℂ, R.PosSemidef → ((act q.N q.L q.E R).trace).re ≤ R.trace.re) ∧
    APFTarget.ProcessRep (drawnSound eps he (T n) (hT n)) (drawnChanges eps he (T n) (hT n)) ∧ APFTarget.StrongTargetAsRuled (drawnFragment eps he (T n) (hT n)) (drawnChanges eps he (T n) (hT n))
  /-- and every channel, on every state at once -/
  channels : ∀ (n r : ℕ) (K : Fin r → Matrix (Fin n) (Fin n) ℂ), ∑ i, (K i)ᴴ * K i = 1 → ∀ ε : ℝ, 0 < ε →
    ∃ p : Change eps (T n), ∀ F : KeptApart n, ∀ a b, ‖densityOf (made p.E F.1) a b - (∑ i, K i * densityOf F.1 * (K i)ᴴ) a b‖ < ε

end APFSib.Lines
