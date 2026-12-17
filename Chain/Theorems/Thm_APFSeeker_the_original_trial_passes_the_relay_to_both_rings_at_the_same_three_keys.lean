/-
APF Foundation Ledger — private research, Seeker 197
name: APFSeeker_the_original_trial_passes_the_relay_to_both_rings_at_the_same_three_keys
title: The original B06 trial uses both members and has a different admissible response at the same price
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 196, the original ring tick, the two-bank reading, Paper 6 SideOpen and Sib Part 10.
statement: The original B06 trial uses both members and has a different admissible response at the same price. Original supplied receiver and chosen mark wiring only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_chosen_response_locks_the_relative_phase_but_service_does_not_require_it
import Theorems.Thm_APFSeeker_a_fixed_grid_word_cannot_copy_the_two_open_headings

set_option autoImplicit false

namespace Seeker.Drive197

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open APFMark.Inside (twoModulators signZ Wire runWire drawCell)
open APFPaper6.TurnRule3 (Num4 weight)
open APFPaper6.MarkWorld (relay SideOpen partOn)
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89)
open Seeker.Interface149 (input eight)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Knock132 (after nativeWord)
open Seeker.Time185 APFOne.TurnWriter
open Seeker.Frame194 (Pair paired reading served vector)
open Seeker.Relay196 (bank members present reopened recoverWire)
open APFSib.Undoing (famSum)
open APFOne.RelativeRead (eqE)
open Seeker.Split150 (tick)

open Seeker.Cells151 (residual)

/-- The two distinct drives are read from one and the same displayed family.
The complete histories include both original starts and all the spent prefix keys. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ a : Pair, ∀ b : Bool,
      let w := startLeg 0 0
      let v := w.append present
      let d := bank home
      HeldGrid138.OriginalRun C hr b 1 ∧ served C hr b w home a ∧
      Complete C hr b v d ∧
      members d = [APFSib.Undoing.splitA (reading home),APFSib.Undoing.splitB (reading home)] ∧
      famSum (members d) = relay (reading home) ∧
      Executes step respond d (endRoom home) ∧
      Complete C hr b (v.append loadWord) (loaded d) ∧
      Complete C hr b ((v.append loadWord).append (four 0)) (advance 0 (loaded d)) ∧
      ((cycle a).1 ≠ a.1 ↔ SideOpen true (famSum (members d))) ∧
      ((cycle a).2 ≠ a.2+1 ↔ SideOpen false (famSum (members d))) ∧
      served C hr b (w.append lap) (endRoom home) (cycle a) ∧
      served C hr b (w.append bypass) (bypassRoom home) (a.1,a.2+1) ∧
      residual C (endRoom home) ≠ residual C (bypassRoom home) ∧
      (∃ k : Fin 2, ∃ x : Bool,
        answer C hr b (w.append lap) (endRoom home) k x ∧
        answer C hr b (w.append bypass) (bypassRoom home) k (!x)) ∧
      ∀ n : ℕ,
        served C hr b (repeatWord w n) (endRoom^[n] home) (cycle^[n] a) ∧
        (endRoom^[n] home).1 = home.1 ∧
        aligned (cycle^[n+2] a) ∧
        Complete C hr b ((repeatWord w (n+2)).append present) (bank (endRoom^[n+2] home)) ∧
        measured (endRoom^[n+2] home) = (8,0) := by
  obtain ⟨a,h⟩ := Frame194.originalPair C hc hr
  refine ⟨a,?_⟩
  intro b
  have start := (h b).2
  have ready := (Relay196.presentPaid start).2
  have on : ∀ i, value ((bank home).2.1 i) = true := (Frame194.secondPaid start).2.1
  have stages := paid ready on
  have views := Relay196.relayFamily start
  have acts := (witness start).2.2.2.2
  have c := control start
  refine ⟨(HeldGrid138.named C hc hr b 1).1,start,ready,views.1,views.2.1,
    runResponse (bank home),stages.1,stages.2.1,acts.1,acts.2,c.1,c.2.1,
    c.2.2.2.1,c.2.2.2.2,?_⟩
  intro n
  have f := chain start n
  have l := locked start n
  exact ⟨f.1,f.2.1,l.2.1,l.2.2.1,l.2.2.2.1⟩

/-- The fixed preparation for the three successive patterns is served on both launches. -/
theorem originalSchedule (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ p : Fin 4, ∀ b : Bool,
      let r := pairedStart home
      let v := samePhase (startLeg 0 0)
      HeldGrid138.OriginalRun C hr b 1 ∧
      served C hr b v r (p,p) ∧
      measured r = (4,4) ∧
      served C hr b (v.append lap) (endRoom r) (p+1,p+2) ∧
      measured (endRoom r) = (0,8) ∧
      served C hr b ((v.append lap).append lap) (endRoom (endRoom r)) (p+1,p) ∧
      measured (endRoom (endRoom r)) = (8,0) ∧
      served C hr b (((v.append lap).append lap).append lap)
        (endRoom (endRoom (endRoom r))) (p+2,p+1) := by
  obtain ⟨a,h⟩ := Frame194.originalPair C hc hr
  exact ⟨a.1, fun b => ⟨(HeldGrid138.named C hc hr b 1).1,three (h b).2⟩⟩

end Seeker.Drive197
