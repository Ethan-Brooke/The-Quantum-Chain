/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 134
name: APFSeeker_the_original_knock_can_turn_the_incoming_field_before_the_same_four_lap_crossing
title: The native coupled knock prepares the second test of one fixed port
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 134. Paper 24 Supplement v1.5, Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, original trace and signed preparation 128.
statement: A turned and unturned input can be reached from the same original prepared service. The knock and both flights preserve the full task and the four-key bill.
-/
import Theorems.Thm_APFSeeker_the_two_four_lap_flights_execute_on_the_original_prepared_serving_trial_with_the_full_task
import Definitions.Def_APFSeeker_TheFlatFieldFlightOfFourLapsOnEachWay
import Theorems.Thm_APFSeeker_repeated_original_coupled_knocks_execute_and_use_only_existing_keys
import Theorems.Thm_APFSib_on_the_original_occupant_the_coupled_knock_keeps_the_two_cell_records_the_original_word_keeps_so_the_AT51_route_is_empty_and_the_drawn_cells_keep_every_reading

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFPaper6.TwoWaysGrid (onlyAtJ zeroJ)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Match128 (finished written prepared word key)
open Seeker.Dispatch (keys Room)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
open Seeker.NativeFlight134 (endRoom flight)
namespace Seeker.PhaseTest134

private theorem one (side : Bool) (x : Room) :
    (FieldLap130.afterLap side x).1.2 = Field134.oneLap side x.1.2 := by cases side <;> rfl

theorem project (side : Bool) (n : ℕ) (x : Room) :
    (NativeFlight134.advance side n x).1.2 = Field134.laps side n x.1.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (FieldLap130.afterLap side (NativeFlight134.advance side n x)).1.2 = Field134.oneLap side _
    rw [one,ih]

theorem reachedField (x : Room) : (endRoom x).1.2 = Field134.out x.1.2 := by
  rw [endRoom,project,project,Field134.out]

theorem originalInput : (finished false named83).1.2 = Field134.input 8 (-8) 8 8 :=
  Match128.finishedField128 false named83

theorem turnedInput : (act knock (finished false named83)).1.2 = Field134.input 8 8 (-8) 8 := by
  change turnField (finished false named83).1.2 = _
  rw [originalInput]
  funext p r
  by_cases h : p = site ∧ r = site
  · obtain ⟨rfl,rfl⟩ := h
    rfl
  · simp only [turnField,Field134.input,onlyAtJ,if_neg h]
    rfl

theorem phaseTask (C : NNReal) (hr : Respects C) (b : Bool) (k : ℕ)
    (met : satisfies C hr (finished b named83)) :
    satisfies C hr ((act knock)^[k] (finished b named83)) := by
  have drawn (i : Fin 2) : LawsOfForm.value ((finished b named83).2.1 i) = true :=
    APFSib.OriginalReEntry.the_original_word_draws_both_cells (written b named83).2 i
  obtain ⟨grid, marks⟩ :=
    APFSib.OriginalReEntry.the_drawn_cells_keep_every_reading_the_occupant_carries
      site (finished b named83) (drawn 0) (drawn 1) k
  intro t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  have old := met _ (Finset.mem_map.mpr ⟨d,hd,rfl⟩)
  change d.val (finished b named83) = true at old
  change d.val ((act knock)^[k] (finished b named83)) = true
  rcases Finset.mem_insert.mp hd with rfl | hi
  · exact grid.trans old
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    exact (marks i).trans old

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : ℕ) :
    let x := FirstPairRecord.start site b named83
    let y := finished b named83
    let t := (act knock)^[k] y
    let z := endRoom t
    let w := (word.append (Knock370.word k)).append flight
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (prepared b named83) y ∧
    InClass C gTwo (prepared b named83) Derivation.sameWord.val ∧
    satisfies C hr y ∧ Executes step (Knock370.word k) y t ∧ satisfies C hr t ∧
    Executes step flight t z ∧ Executes step w x z ∧ satisfies C hr z ∧
    charge Derivation.sameWord.val.2 = keys ∧ charge w = insert key keys ∧
    (∀ ε, Price086.bill86 ε w = 4 * ε) ∧
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,w.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (insert key keys ∪ charge u) ≤ cap C gTwo) := by
  intro x y t z w
  obtain ⟨own,member,_,serve,ad,_,met,ran,three,paid,_,_,_⟩ :=
    Run128.served C hc hr b named83 (Match128.firstOpen128 b named83) (Match128.pairOpen128 b named83)
  have phaseRun : Executes step (word.append (Knock370.word k)) x t :=
    (executes_append step _ _ _ _).2 ⟨_,ran,Knock370.run k y⟩
  have whole : Executes step w x z :=
    (executes_append step _ _ _ _).2 ⟨_,phaseRun,NativeFlight134.execute t⟩
  have tagged : charge w = insert key keys := by
    change charge ((word.append (Knock370.word k)).append flight) = _
    rw [charge_append,NativeFlight134.freeFlight,Finset.union_empty,charge_append,paid]
    exact Finset.union_eq_left.mpr ((Knock370.keys k).trans (Finset.subset_insert _ _))
  have size : calibration gTwo (charge w) = 4 := by rw [tagged,← Run128.chargeAll]; exact Run128.sizeAll
  have kept := phaseTask C hr b k met
  refine ⟨own,member,serve,ad,met,Knock370.run k y,kept,NativeFlight134.execute t,whole,
    NativeFlight134.fullTask C hr false 4 _ (NativeFlight134.fullTask C hr true 4 t kept),
    three,tagged,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [size,mul_comm]
  · change ((∃ v, Executes step w x v) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [size]
    exact and_iff_right ⟨_,whole⟩
  · intro j u
    rw [← tagged]
    exact Close124.fitsAfter C w whole u

end Seeker.PhaseTest134
