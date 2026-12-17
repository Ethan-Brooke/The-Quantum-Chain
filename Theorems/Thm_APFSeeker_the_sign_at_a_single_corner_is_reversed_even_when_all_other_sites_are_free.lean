/-
APF Foundation Ledger — private research, Seeker 248
name: APFSeeker_the_sign_at_a_single_corner_is_reversed_even_when_all_other_sites_are_free
title: An equal or opposite nonzero pair changes sign under the field partner for either stripe
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, raw orientation clause, Source242, Loader244 and Timing247.
statement: An equal or opposite nonzero pair changes sign under the field partner for either stripe. Original world supplied. Sign calibration tested separately.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoNonzeroEntriesOfOneCorner
import Theorems.Thm_APFSeeker_the_two_earlier_starting_rooms_agree_in_every_admission_test_and_at_every_policy

set_option autoImplicit false

namespace Seeker.Origin248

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

open Seeker.Source242 (stripe bar)

theorem pairFlip (j : Joint2) (b i : Bool) (h : signedPair j i) :
    signedPair (bar b j) (!i) := by
  cases b <;> cases i <;> simp [signedPair,bar] at h ⊢ <;> omega

theorem pairUnique (j : Joint2) (i k : Bool) (a : signedPair j i) (b : signedPair j k) :
    i = k := by
  cases i <;> cases k <;> simp [signedPair] at a b ⊢ <;> omega

theorem markFixed (d : ℤ) (s : Room) : tag (partner d s) = tag s := by
  have h := (Raw243.equalMarks 0 (partner d s) s rfl).1
  exact congrArg (fun a : Memory =>
    ((readD (context89 a 0)).1 == (readD (context89 a 1)).1)) h

theorem scaledPair (i : Bool) (r t : ℤ) (nonzero : r ≠ 0 ∨ t ≠ 0) :
    signedPair (CornerScalar.joint (r,t) (inlet (factors i i) site bottom)) i := by
  have a : (inlet (factors i i) site bottom).1.r = (if i then -1 else 1) := by cases i <;> rfl
  have b : (inlet (factors i i) site bottom).1.x = 0 := by cases i <;> rfl
  have c : (inlet (factors i i) site bottom).2.r = -1 := by cases i <;> rfl
  have d : (inlet (factors i i) site bottom).2.x = 0 := by cases i <;> rfl
  simp only [signedPair,CornerScalar.joint,CornerScalar.num,TwoWays.cmul,a,b,c,d]
  cases i <;> simp [nonzero]

end Seeker.Origin248
