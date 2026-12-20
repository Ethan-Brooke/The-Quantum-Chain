/-
APF Foundation Ledger — private research, Seeker 250
name: APFSeeker_the_lower_match_fixes_the_first_rings_independent_turns_modulo_four
title: Returning the first comparison after a knock history requires exactly whole cycles of the first ring alone
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, record 200, Origin248 and Contact249.
statement: Returning the first comparison after a knock history requires exactly whole cycles of the first ring alone. Original world supplied. Exact blank packet. No cosmological initial condition assumed.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_any_interleaving_of_the_three_native_knocks_preserves_the_copied_history_description
import Theorems.Thm_APFSeeker_a_single_earlier_field_excludes_the_opposite_calibrated_preparation
import Theorems.Thm_APFSeeker_one_copy_of_the_held_ring_can_supply_either_setting_without_changing_the_field

set_option autoImplicit false

namespace Seeker.Ancestry250

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.RingTest (D readD rev J)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open Seeker.Fork240 (factors ready history)
open Seeker.Source241 (reaches)
open Seeker.Raw243 (native reset)
open Seeker.Past245
open Seeker.Loader244 (inlet)
open Seeker.Knock132 (nativeWord after)
open APFSib.JointSheets
open Seeker.Sheet222 (joint eqSign)
open Seeker.Test231 (twice testWord checked finish)
open Seeker.Homes223 (toJ toN)
open Seeker.Read246
open APFTwoG.TwoWays (firstOpen jcmul)
open LawsOfForm APFOccupant.AnyRings APFOccupant.RingWords
open APFMark.Inside (Wire twoModulators runWire drawCell readsCell firstOf secondOf signZ)

open Seeker.Timing247
open Seeker.Source242 (partner everyWord fragment)
open APFOne.FieldContinuation (Tree)

open Seeker.Origin248 (bottom entrance)
open Seeker.Raw243 (headings)
open Seeker.Knock132 (heldAfter nativeRuns nativeCost)
open Seeker.Source241 (actualTurn opposed alive)
open Seeker.Five097 (canonical97)

open Seeker.Contact249
open Seeker.Origin248 (earlierSign turns counts)
open APFPaper6.TwoWaysGrid (JField)
theorem seed (m : Memory) (i : Bool) :
    let z := copiedStart (cutAt m i)
    chart i (view z).1 0 0 z := by
  intro z
  obtain ⟨_,h,e,_⟩ := originOfPair (cutAt m i)
  have k : z = cutAt z.2 i := (sameGain (m := m) (i := i) true).2
  have f : z.1.2 = inlet (packetAt (gainFor z.2 i) i) := congrArg (fun s : Room => s.1.2) k
  have p : z.1.1 = fun _ => false := congrArg (fun s : Room => s.1.1) k
  refine ⟨h,fun r => congrFun p r,?_,rfl,congrArg readD e⟩
  rw [f,inputGain,heldHead _ h]
  rfl

theorem period (a : ℕ) (d : D) : along a d = d ↔ a % 4 = 0 := by
  unfold along
  rw [rotation]
  exact (show ∀ x : D, ∀ n : Fin 4, (J^[n.val]) x = x ↔ n.val = 0 by decide +kernel)
    d ⟨a % 4,Nat.mod_lt _ (by decide)⟩

theorem asInput {s : Room} {i : Bool} {d : D} {a b : ℕ} (h : chart i d a b s) :
    s = startAtGain (frameGain d i) s.2 i :=
  Prod.ext (Prod.ext (funext h.2.1) h.2.2.1) rfl

theorem firstIff {s : Room} {i : Bool} {d : D} {a b : ℕ} (h : chart i d a b s) :
    (Agree (0,0) site bottom (startRow s) ↔ a % 4 = 0) ∧
    (s = cutAt s.2 i ↔ a % 4 = 0) := by
  have q : headRead s = J (along a d) :=
    (heldHead s h.1).trans (congrArg J h.2.2.2.1)
  have r : gainFor s.2 i = frameGain (along a d) i := by rw [inputGain,q]; rfl
  have g : frameGain d i = gainFor s.2 i ↔ a % 4 = 0 := by
    rw [r]
    exact (show ∀ (i : Bool) (x y : D), frameGain x i = frameGain y i ↔ y = x by
      decide +kernel) i d (along a d) |>.trans (period a d)
  have p : Agree (0,0) site bottom (startRow s) ↔ a % 4 = 0 :=
    (congrArg (fun t => Agree (0,0) site bottom (startRow t)) (asInput h)).to_iff.trans
      ((calibrated (frameGain d i) s.2 i).1.trans g)
  refine ⟨p,fun e => p.mp ?_,fun e => ?_⟩
  · exact ((congrArg (fun t => Agree (0,0) site bottom (startRow t)) e).to_iff).mpr (low _ _)
  · exact (asInput h).trans (congrArg (fun k => startAtGain k s.2 i) (g.mpr e))

end Seeker.Ancestry250
