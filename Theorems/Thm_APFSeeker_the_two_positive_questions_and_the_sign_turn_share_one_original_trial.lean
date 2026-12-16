/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_the_two_positive_questions_and_the_sign_turn_share_one_original_trial
title: The short test controls the whole disturbed sequence on the actual trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original service from row 138 of the research sequence, the serial input tests and the recovery word, followed by the actual sign advance.
statement: One phase works for both launches. The two readouts complete before the sign advance and all later low updates. For each qualified drawing, agreement with the first read forces the wiring, and agreement with the second is equivalent to the observed low response.
-/
import Theorems.Thm_APFSeeker_the_single_original_pulse_is_exactly_the_demand_for_the_low_response
import Theorems.Thm_APFSeeker_moving_a_single_high_drive_changes_the_test_at_the_same_charge

set_option autoImplicit false

namespace Seeker.Source190

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open Seeker.Time185
open APFOne.TurnWriter
open Seeker.Return (cls)
open APFOccupant.OnTheOriginal (Obj profileReading)
open APFMark.Inside (twoModulators Wire)
open APFMark.Wired
open Seeker.Held094 (memory94 setWord94 decode94)
open Seeker.Cells151 (residual readCell)

open Seeker.Origin188 (Gates answer op run turn)
open Seeker.Split150 (feedback)

open APFSib.EightMarks (Net HalfTurn inputAt e4Net valueOf)


open Seeker.Origin188 (probeAt result commands inspect)

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ∃ n : Fin 4, ∀ b : Bool,
      let s := reached 0 n.val home
      let y := result s returnTest
      let r := restored s
      HeldGrid138.OriginalRun C hr b 0 ∧
      Complete C hr b (startLeg 0 n.val) s ∧ atPhase 0 s 0 ∧
      Complete C hr b (probeAt n returnTest []) y ∧ cls C y = cls C s ∧
      Complete C hr b (sequenceAt n) (pulseEnd s) ∧
      Complete C hr b (resetAt n) r ∧ atPhase 0 r 0 ∧
      cls C r = cls C s ∧ residual C r = residual C s ∧
      (∀ k : ℕ, let u := afterTurn k
                let p := (resetAt n).append (commands u)
                let z := result r u
                Complete C hr b p z ∧
                context89 z.2 0 = (false,run (eight 0) u) ∧
                charge (p.append inspect) = keys ∧
                (InClass C gTwo (launch b) ⟨gTwo,p.append inspect⟩ ↔
                  run (eight 0) u 3 = true)) ∧
      (∀ w : Net 8, ordinary w → HalfTurn w eight →
        ((InClass C gTwo (launch b) ⟨gTwo,probeAt n returnTest []⟩ ↔
          predict w returnTest 3 = true) ↔ w = e4Net) ∧
        ((InClass C gTwo (launch b) ⟨gTwo,sequenceAt n⟩ ↔
          predict w [1,0,0] 3 = true) ↔
            ∀ k, predict w (afterTurn k) = (context89 (result r (afterTurn k)).2 0).2)) := by
  obtain ⟨n,go⟩ := Origin188.named C hc hr
  refine ⟨n,?_⟩
  intro b
  obtain ⟨base,cost,hp,_⟩ := go b
  obtain ⟨a,eq,d,z,lit,again,backEq,rest⟩ := paidPair C hc hr b n hp
  have next (k : ℕ) := flight C hr b _ _ z lit again (afterTurn k)
  refine ⟨base,cost,hp,a,eq,d,z,again,backEq,rest,next,?_⟩
  intro w h hs
  refine ⟨(demand C hc hr b n hp w h hs).2,?_⟩
  have scheduled := d.2.1
  constructor
  · intro same k
    have predicted := (sameResponse w h hs).mp (same.mp scheduled) k
    exact predicted.trans (congrArg Prod.snd (next k).2.1).symm
  · intro agree
    refine ⟨fun _ => (sameResponse w h hs).mpr ?_,fun _ => scheduled⟩
    intro k
    exact (agree k).trans (congrArg Prod.snd (next k).2.1)

end Seeker.Source190
