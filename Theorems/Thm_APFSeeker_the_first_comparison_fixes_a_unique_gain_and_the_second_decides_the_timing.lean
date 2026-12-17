/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_the_first_comparison_fixes_a_unique_gain_and_the_second_decides_the_timing
title: One local match fixes the entire amplitude and the other tests the old timing condition
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: One local match fixes the entire amplitude and the other tests the old timing condition. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_two_pointwise_agreements_with_one_orientation_force_the_correct_sampling_time

set_option autoImplicit false

namespace Seeker.Contact249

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

theorem readSame {s t : Room} (e : s.2 = t.2) :
    headRead s = headRead t ∧ tag s = tag t := by
  have h := (Raw243.equalMarks 0 s t e).1
  refine ⟨(headCurrent s).trans (Eq.trans ?_ (headCurrent t).symm),?_⟩
  · exact congrArg (fun a : Memory => J (readD (context89 a 0))) h
  · exact congrArg (fun a : Memory =>
      ((readD (context89 a 0)).1 == (readD (context89 a 1)).1)) h

theorem nonzero : ∀ x : D, output x ≠ (0,0) := by decide

theorem calibrated (g : ℤ × ℤ) (m : Memory) (i : Bool) :
    let s := entrance m i
    let t := startAtGain g m i
    (Agree (0,0) site bottom (startRow t) ↔
      g = output (if i then rev (headRead s) else headRead s)) ∧
    (bothRows t ↔ g = output (if i then rev (headRead s) else headRead s) ∧
      fitsInput (table s) i) := by
  intro s t
  obtain ⟨a,b⟩ := readSame (s := t) (t := s) rfl
  have c : Agree (0,0) site bottom (startRow t) ↔
      g = output (if i then rev (headRead t) else headRead t) := (contacts g m i).1
  rw [a] at c
  refine ⟨c,(matchRule g m i).1.trans ?_⟩
  exact and_congr c ((timing t i).trans ((iff_of_eq (congrArg (· = i) b)).trans (timing s i).symm))

theorem oneGain (m : Memory) (i : Bool) :
    (∃! g, Agree (0,0) site bottom (startRow (startAtGain g m i))) ∧
    ((∃! g, g ≠ (0,0) ∧ bothRows (startAtGain g m i)) ↔
      fitsInput (table (entrance m i)) i) := by
  let x := headRead (entrance m i)
  let g := output (if i then rev x else x)
  refine ⟨⟨g,(calibrated g m i).1.mpr rfl,fun z h => (calibrated z m i).1.mp h⟩,?_⟩
  constructor
  · rintro ⟨z,⟨_,h⟩,_⟩
    exact ((calibrated z m i).2.mp h).2
  · intro h
    exact ⟨g,⟨nonzero _,(calibrated g m i).2.mpr ⟨rfl,h⟩⟩,
      fun z hz => ((calibrated z m i).2.mp hz.2).1⟩

end Seeker.Contact249
