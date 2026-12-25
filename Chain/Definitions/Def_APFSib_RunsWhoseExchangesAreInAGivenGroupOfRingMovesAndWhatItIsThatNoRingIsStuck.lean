/-
name: APFSib_RunsWhoseExchangesAreInAGivenGroupOfRingMovesAndWhatItIsThatNoRingIsStuck
title: Runs whose exchanges are in a given group of ring moves and what it is that no ring is stuck
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: OkRun, OkFam, OkEv, NoneStuck, evens, round, pick, fragmentG, changesG, soundG. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFBuilder_With_the_added_up_score_K2_K4_K5_and_the_closing_theorem_hold_with_the_rule_for_what_follows_a_kept_record_left_open
import Theorems.Thm_APFBuilder_With_the_added_up_score_K3_holds_in_forms_with_the_circle_exact_and_at_any_numbers_the_two_ended_score_is_the_bills_and_no_more
import Definitions.Def_APFSib_K1OnTalliesTheScoreOnTheRealSpanOfTalliesNumbersTheReadingAcrossTheKnockTheClassesRunsMakeFromOneRingAndTheWordScoreReadOnTallies
import Mathlib.GroupTheory.Perm.Sign

set_option autoImplicit false

namespace APFSib.FewerMoves

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFBuilder.K1Closed APFSib.K1Experiments APFSib.K1FromTheTable Matrix

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K3OnTheOccupant hiding IsLoop loop_iff

open APFSib.K4OnTheOccupant APFSib.K5OnTheOccupant

open APFSib.ClosingOnTheOccupant hiding share Question Asked Change paid sound fragment changes the_bills_say the_share_is_a_trace every_channel_is_approached every_measurement_is_approached every_change_is_a_channel the_far_end_as_ruled

open APFBuilder.AddedUp

open scoped ComplexOrder

variable {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))

def OkRun (w : List (RMove n)) : Prop := ∀ σ, RMove.exch σ ∈ w → σ ∈ G

def OkFam (S : List (List (RMove n))) : Prop := ∀ w ∈ S, OkRun G w

def OkEv (E : Event n) : Prop := ∀ S ∈ E, OkFam G S

def NoneStuck : Prop := ∀ i j : Fin n, ∃ σ ∈ G, σ i = j

/-- the moves with an even number of swaps: never two rings swapped with the rest left -/
def evens (n : ℕ) : Subgroup (Equiv.Perm (Fin n)) := (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ).ker

/-- every ring knocked, `k` times over -/
def round (n k : ℕ) : List (RMove n) := (List.replicate k ((List.finRange n).map RMove.knock)).flatten

/-- two allowed runs that are one entry of the matrix, twice -/
def pick (a : Fin n) (τ : Equiv.Perm (Fin n)) (m : ℕ) : List (List (RMove n)) :=
  [round n m ++ [.exch τ], round n (m + 2) ++ [.knock a, .knock a, .exch τ]]

variable {G}

variable (eps : ℝ) (heps : 0 < eps) (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

variable (G) in
/-- the fragment whose questions and measurements are made of allowed runs -/
noncomputable def fragmentG : APFTarget.Fragment where
  St := Kept n
  Ef := {q : Question eps T // OkEv G q.E}
  Ms := {M : Asked eps T // ∀ o, OkEv G (M.E o)}
  Out M := Fin M.1.k
  outFin _ := inferInstance
  effectOf M o := ⟨(fragment eps heps T hT).effectOf M.1 o, M.2 o⟩
  weight F q := share eps T q.1.N q.1.L q.1.E F.1

variable (G) in
/-- its changes, made of allowed runs -/
noncomputable def changesG : APFTarget.Processes (fragmentG G eps heps T hT) where
  Pr := {p : Change eps T // OkEv G p.E}
  act p := (changes eps heps T hT).act p.1

variable (G) in
noncomputable def soundG : APFTarget.SoundRep (fragmentG G eps heps T hT) where
  n := n
  ρ := (sound eps heps T hT).ρ
  e q := (sound eps heps T hT).e q.1
  effects_pos q := (sound eps heps T hT).effects_pos q.1
  states_density := (sound eps heps T hT).states_density
  meas_sum M := (sound eps heps T hT).meas_sum M.1
  weight_trace F q := (sound eps heps T hT).weight_trace F q.1

open APFSib.K2OneRun (left right rings beside)

end APFSib.FewerMoves
