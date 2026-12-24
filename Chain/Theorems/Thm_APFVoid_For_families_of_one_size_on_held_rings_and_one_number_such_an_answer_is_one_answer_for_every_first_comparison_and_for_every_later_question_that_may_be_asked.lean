/-
name: APFVoid_For_families_of_one_size_on_held_rings_and_one_number_such_an_answer_is_one_answer_for_every_first_comparison_and_for_every_later_question_that_may_be_asked
title: For families of one size on held rings and one number such an answer is one answer, for every first comparison and for every later question that may be asked
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 fixedSize, kOne, permitted.
note: That the answer does not change when the last two readings change places is a premise. The word is put in once, before the last member, and is the same for all that is compared. The list of visits is made from the held experiment. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheHistoryOfAListOfReadingsInterruptedOnceBeforeItsLastMember
import Theorems.Thm_APFVoid_An_answer_read_off_the_paid_continuations_that_does_not_change_when_the_last_two_members_change_places_cannot_tell_more_than_the_reach_at_which_the_comparison_ends
import Definitions.Def_APFVoid_AnAnswerThatGoesByThePaidContinuationsAlone

set_option autoImplicit false

noncomputable section

namespace Astra.Family051

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFOne.TurnWriter

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open Lone096 (Tap Tape add play done val cell)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open JointReading096 (finalRoom)

open LineWire096 (finish)

open LiveRounds096 (three four)

open Local046 (suffix)

open TwoRouteCounts096 (probe)

open RouteRim096 (diagonal firstLap secondLap)

open TwoWaysGrid (JField tickFirst tickSecond)

open Reopen096 (Live)

open SingleReturn096 (single)

open Sweep096 (back)

open NativeGuard096 (data)

open Flight047 (R S)

open Erase047 (writes)

open Seeker.Cells151 (residual)

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K1OnNRings APFSib.K2Readout APFSib.K1FromTheTable

open APFBuilder.Derived662 APFBuilder.Derived661 APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open Pair050 (line row)

open Swap051 (reads)

open Exclude051 (admits)

variable {n : ℕ} {Y : Type*}

theorem fixedSize (w : W) (pay : charge w ⊆ keys) (A : W → Y) (k : reads A)
    (h : blind w A n) (P Q : List (Outs n)) (x : made w P) (y : made w Q)
    (len : P.length=Q.length) (v : val (line P)=val (line Q)) :
    A (experiment w P)=A (experiment w Q) := by
  cases P with
  | nil =>
    cases Q with
    | nil => rfl
    | cons => simp at len
  | cons a P =>
    cases Q with
    | nil => simp at len
    | cons b Q =>
      have e : atEnd (line (a::P))=atEnd (line (b::Q)) := by
        rw [equal,Pair050.width,Pair050.width,len]
        exact ⟨rfl,v⟩
      exact Swap051.oneSwap w pay A k (line P) (row a) (line Q) (row b) (line P) x y e
        (h a b P)

variable (w : W) (pay : charge w ⊆ keys) (A : W → Y) (k : reads A) (h : blind w A n)

variable (T : Outs n → List (Hold n)) (hT : ∀ o, Tests (T o) o)

include pay k h hT in
theorem kOne (P Q E : List (Outs n)) (x : made w (ends T E P)) (y : made w (ends T E Q))
    (len : P.length=Q.length) (e : famNum P=famNum Q) :
    A (experiment w (ends T E P))=A (experiment w (ends T E Q)) := by
  apply fixedSize w pay A k h _ _ x y
  · have size (Uo : List (Outs n)) : (ends T E Uo).length=E.length*Uo.length :=
      Ask050.lengthMap E _ _ (fun _ => List.length_map _)
    rw [size,size,len]
  · have z := (Scope050.each 1 T (by norm_num) hT P Q).mpr e E
    unfold KOne050.table Bill050.read at z
    rw [one_mul,one_mul] at z
    exact_mod_cast z

include pay k h hT in
theorem permitted (P Q : List (Outs n)) (i : MayBeAsked n)
    (x : made w (Ask050.outputs T P i)) (y : made w (Ask050.outputs T Q i))
    (len : P.length=Q.length) (e : famNum P=famNum Q) :
    A (experiment w (Ask050.outputs T P i))=A (experiment w (Ask050.outputs T Q i)) := by
  have eq := (they_are_enough 1 T hT P Q).mpr (APFBuilder.Derived661.fixed_by_the_number 1 T hT P Q e)
  apply fixedSize w pay A k h _ _ x y
  · have m (Uo : List (Outs n)) : (Ask050.outputs T Uo i).length =
        (i.1.1.length*Uo.length)*((i.1.2.1+i.1.2.2.length)*(i.1.1.length*Uo.length)) := by
      let F := endsAfter i.1.1 Uo
      let S := reference n i.1.2.1 ++ i.1.2.2
      have b : F.length=i.1.1.length*Uo.length := by
        unfold F endsAfter
        exact Ask050.lengthMap _ _ _ (fun _ => List.length_map _)
      have c : S.length=i.1.2.1+i.1.2.2.length := by simp [S,reference]
      have target : (Ask050.outputs T Uo i).length=F.length*(S.length*F.length) := by
        unfold Ask050.outputs endsOf
        refine Ask050.lengthMap _ _ _ (fun _ => ?_)
        refine Ask050.lengthMap _ _ _ (fun _ => ?_)
        exact List.length_map _
      rw [target,b,c]
    rw [m,m,len]
  · exact (Link050.scale 1 T (by norm_num) P Q i).mp (congrFun eq i)

end Astra.Family051
