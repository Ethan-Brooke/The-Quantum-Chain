/-
name: APFSib_StatesQuestionsMeasurementsAndChangesMadeOfCrossings
title: States questions measurements and changes made of crossings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: KeptApart, shareOf, Question, Measurement, Change, made, densityOf, readState, pairForm, pairFam, pairKept, atFirst, atSecond, both'. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_AnEventOfMergedRunsAndWhatItReturnsBesideAReferenceAndK5InLinesCrossed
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

/-- a state: families of settled forms kept apart, at least one of them with a number that is not nought -/
abbrev KeptApart (n : ℕ) : Type := {F : List (Fam n) // ∃ P ∈ F, number P ≠ 0}

/-- **the share of whole bills** that an event returns on families kept apart, against `N` references of `L` times nothing -/
noncomputable def shareOf (eps : ℝ) (T : Outs n → DataRun n) (N L : ℕ) (E : Ev n) (F : List (Fam n)) : ℝ :=
  (E.map fun S => (F.map fun P => own eps T S P).sum).sum / (N * (F.map fun P => own eps T (List.replicate L nothing) P).sum)

structure Question (eps : ℝ) (T : Outs n → DataRun n) where
  N : ℕ
  L : ℕ
  E : Ev n
  hN : 1 ≤ N
  hL : 1 ≤ L
  most : ∀ F : KeptApart n, shareOf eps T N L E F.1 ≤ 1

structure Measurement (eps : ℝ) (T : Outs n → DataRun n) where
  k : ℕ
  N : ℕ
  L : ℕ
  E : Fin k → Ev n
  hN : 1 ≤ N
  hL : 1 ≤ L
  all : ∀ F : KeptApart n, ∑ o, shareOf eps T N L (E o) F.1 = 1

structure Change (eps : ℝ) (T : Outs n → DataRun n) where
  N : ℕ
  L : ℕ
  E : Ev n
  hN : 1 ≤ N
  hL : 1 ≤ L
  all : ∀ F : KeptApart n, shareOf eps T N L E F.1 = 1

/-- the families an event's branches make of families kept apart -/
def made (E : Ev n) (F : List (Fam n)) : List (Fam n) := F.flatMap fun P => E.map fun S => after S P

/-- a state's density: each family's number with itself, added up, over its trace -/
noncomputable def densityOf (F : List (Fam n)) : Matrix (Fin n) (Fin n) ℂ := rho (F.map (List.map data))

/-- a state, by what its data read -/
def readState (F : KeptApart n) : Kept n := ⟨F.1.map (List.map data), by obtain ⟨P, hP, h⟩ := F.2; exact ⟨_, List.mem_map_of_mem hP, h⟩⟩

/-- the form at rest that reads a pair, and a family of pairs, and families of them -/
def pairForm (x : Settled' m) (y : Settled' n) : Settled' (m * n) := restOf (across (data x) (data y))

def pairFam (F : Fam m) (G : Fam n) : Fam (m * n) := F.flatMap fun x => G.map (pairForm x)

def pairKept (F : List (Fam m)) (G : List (Fam n)) : List (Fam (m * n)) := F.flatMap fun P => G.map (pairFam P)

/-- a run at the first member, and one at the second -/
noncomputable def atFirst (n : ℕ) (u : DataRun m) : DataRun (m * n) := (⟨_, (first_there u).1⟩ : ∃ Uo : DataRun (m * n), AtFirst u Uo).choose

noncomputable def atSecond (m : ℕ) (v : DataRun n) : DataRun (m * n) := (⟨_, (second_there v).1⟩ : ∃ V : DataRun (m * n), AtSecond v V).choose

/-- the two members' events, asked together: each branch of the one with each of the other -/
noncomputable def both' (E : Ev m) (E' : Ev n) : Ev (m * n) := E.flatMap fun S => E'.map fun S' => andThen (S'.map (atSecond m)) (S.map (atFirst n))

end APFSib.Lines
