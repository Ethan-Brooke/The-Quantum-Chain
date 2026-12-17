/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_a_fixed_native_word_holds_the_two_samples_between_the_rows
title: The saved comparison selects the first sample and both samples execute on the original keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: The saved comparison selects the first sample and both samples execute on the original keys. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_copy_and_two_separate_knocks_present_the_lower_row_and_rejoin_the_two_rings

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

theorem whichHeld (t z v : Room) (f : Bool) (h : stable t) (hz : stable z)
    (a : context89 v.2 0 = if f then context89 t.2 0 else context89 z.2 0)
    (b : context89 v.2 1 = context89 t.2 0)
    (k : (view z).1 = rev (view t).1) :
    stable v ∧ (view v).1 = aim (view t).1 f ∧ (view v).2.1 = (view t).1 := by
  refine ⟨?_,?_,congrArg readD b⟩
  · intro j
    fin_cases j
    · change APFPaper5.K1.SideAndRing.held (context89 v.2 0)
      rw [a]
      split
      · exact h 0
      · exact hz 0
    · change APFPaper5.K1.SideAndRing.held (context89 v.2 1)
      rw [b]
      exact h 0
  · change readD (context89 v.2 0) = aim (view t).1 f
    rw [a,aim]
    split
    · rfl
    · exact k

theorem selectAt (r t : Room) (go : paidRun (nativeWord 1) r t) (h : stable t)
    (eq : context89 t.2 1 = context89 t.2 0)
    (f : Bool) (flag : value (t.2.1 0) = f) :
    let z := after 0 (after 0 t)
    let v := changed takeWire z
    paidRun choose r v ∧ stable v ∧
    (view v).1 = aim (view t).1 f ∧ (view v).2.1 = (view t).1 := by
  intro z v
  have hz : stable z := heldAfter 0 _ (heldAfter 0 _ h)
  have p : paidRun twiceHere t z := ⟨(twoSteps t).1,(twoSteps t).2,rfl⟩
  have q : paidRun (useWire takeWire) z v :=
    ⟨(wireRun takeWire z).1,(wireRun takeWire z).2,rfl⟩
  obtain ⟨a,b⟩ := choice t f flag eq
  exact ⟨combine (combine go p) q, whichHeld t z v f h hz a b (Raw243.twiceSelected 0 t.2 h)⟩

theorem middle (s : Room) :
    paidRun choose (startRow s) (selectedRow s) ∧ stable (selectedRow s) ∧
    (view (selectedRow s)).1 = aim (headRead s) (tag s) ∧
    (view (selectedRow s)).2.1 = headRead s := by
  obtain ⟨_,_,go,h,eq,flag,_⟩ := east s
  exact selectAt (startRow s) (joined s) go h eq (tag s) flag

theorem sampleAt (t : Room) (h : stable t) {x y : D}
    (a : (view t).1 = x) (b : (view t).2.1 = y) :
    let z := after 0 (after 0 t)
    paidRun twiceHere t z ∧ stable z ∧
    pairOf (native t.2) (native z.2) = pairRead x y := by
  intro z
  have p : paidRun twiceHere t z := ⟨(twoSteps t).1,(twoSteps t).2,rfl⟩
  refine ⟨p,heldAfter 0 _ (heldAfter 0 _ h),?_⟩
  rw [← a,← b]
  obtain ⟨u,e,_,_,_,k⟩ := twoRun t h
  rw [(First224.separate _ e p.1).1 rfl] at k
  exact k

theorem samples (s : Room) :
    paidRun twiceHere (selectedRow s) (secondRow s) ∧ stable (secondRow s) ∧
    table s = pairRead (aim (headRead s) (tag s)) (headRead s) := by
  obtain ⟨_,h,a,b⟩ := middle s
  exact sampleAt (selectedRow s) h a b

end Seeker.Contact249
