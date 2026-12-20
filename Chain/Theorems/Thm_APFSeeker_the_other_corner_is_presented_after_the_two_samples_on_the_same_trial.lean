/-
APF Foundation Ledger — private research, Seeker 249
name: APFSeeker_the_other_corner_is_presented_after_the_two_samples_on_the_same_trial
title: An actual second presentation completes the word with the field and book unchanged
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, APFOne.Agree, Timing247 and Origin248.
statement: An actual second presentation completes the word with the field and book unchanged. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_fixed_native_word_holds_the_two_samples_between_the_rows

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

theorem toTop (t : Room) (h : stable t) :
    let p := after 0 (after 0 t)
    let u := sharedAt p
    let z := after 1 u
    paidRun upper t z ∧ stable z ∧
    native z.2 = headings (rev (view t).1) (J (rev (view t).1)) := by
  intro p u z
  have hp : stable p := heldAfter 0 _ (heldAfter 0 _ h)
  have hu : stable u := by
    intro j
    change APFPaper5.K1.SideAndRing.held (context89 (sharedAt p).2 j)
    rw [duplicate]
    exact hp 0
  have a : paidRun twiceHere t p := ⟨(twoSteps t).1,(twoSteps t).2,rfl⟩
  have b : paidRun sharedWord p u := ⟨(wireRun sharedWire p).1,(wireRun sharedWire p).2,rfl⟩
  refine ⟨combine (combine a b) (hitOne 1 u),heldAfter 1 _ hu,?_⟩
  change headings (readD (context89 (Knock132.afterMem 1 u.2) 0))
      (readD (context89 (Knock132.afterMem 1 u.2) 1)) = _
  rw [Raw243.unselected 1 0 _ (by decide),actualTurn 1 _ (hu 1)]
  unfold u
  rw [duplicate,duplicate,show readD (context89 p.2 0) = rev (view t).1 from Raw243.twiceSelected 0 t.2 h]

theorem west (s : Room) :
    paidRun upper (secondRow s) (endRow s) ∧ stable (endRow s) ∧
    native (endRow s).2 = headings (aim (headRead s) (tag s)) (J (aim (headRead s) (tag s))) := by
  obtain ⟨u,v,w⟩ := toTop (secondRow s) (samples s).2.1
  have a : (view (secondRow s)).1 = rev (view (selectedRow s)).1 :=
    Raw243.twiceSelected 0 (selectedRow s).2 (middle s).2.1
  have d : ∀ x : D, rev (rev x) = x := by decide
  have e : rev (view (secondRow s)).1 = aim (headRead s) (tag s) :=
    (congrArg rev a).trans ((d _).trans (middle s).2.2.1)
  exact ⟨u,v,w.trans (congrArg (fun x => headings x (J x)) e)⟩

theorem path (s : Room) : paidRun route s (endRow s) :=
  combine (combine (combine (east s).1 (middle s).1) (samples s).1) (west s).1

theorem headCurrent (s : Room) : headRead s = J (view (Return.settled s)).1 := by
  obtain ⟨_,_,_,_,_,_,x,_⟩ := east s
  exact x.trans (congrArg (fun d => J (readD d)) ((enter s).2.2.2.2.1 0))

end Seeker.Contact249
