/-
name: APFVoid_A_question_that_may_be_asked_of_a_family_is_delivered_to_096_as_one_history_whose_length_is_the_number_of_its_comparisons_times_the_rings_so_its_length_tells_the_size
title: A question that may be asked of a family is delivered to 096 as one history whose length is the number of its comparisons times the rings, so its length tells the size
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 execute, lengthMap, length, oneQuestion, exactSize, detectSize.
note: The list of visits is made from the held experiment and is not carried over by any one physical step. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheOutputsThatAQuestionThatMayBeAskedComparesTheHistoryThatDeliversThemAndItsLength
import Theorems.Thm_APFVoid_A_completed_reading_sent_ring_by_ring_to_contacts_of_096_two_marked_outputs_forward_two_unmarked_back_and_a_split_vacant_reads_as_its_marked_outputs_less_its_rings
import Definitions.Def_APFVoid_ARingOfACompletedReadingAsOneContactOf096AndAListOfReadingsAsAHistory

set_option autoImplicit false

noncomputable section

namespace Astra.Ask050

open APFPaper1.Continuation APFOne

open APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld APFSib.K1Experiments

open APFSib.K2Readout APFSib.K1OnNRings APFSib.K1FromTheTable

open APFSib.K2OnTheOccupant APFSib.K2FixedClose APFSib.K5OnTheOccupant

open APFBuilder.Derived661 APFBuilder.Derived662

open Lone096 (Tap Tape cell done play val)

open Lone096.Tap

open Divide047 (point atEnd equal)

open Balance046 (together)

open Reading048 (sync signed cancellation)

open ReturnPass096 (blank)

open EmissionMultiplicity (source W)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open JointReading096 (finalRoom)

open LiveRounds096 (three four)

open APFOccupant.RingWords APFOccupant.RingWordsSpread

open Pair050 (line row width join)

variable {n : ℕ}

theorem execute (T : Outs n → List (Hold n)) (P : List (Outs n)) (x : MayBeAsked n) :
    Seeker.Persistence307.paid 1 Reopen096.hr source (done (run T P x))
      (finalRoom ((run T P x).map cell)) ∧ charge (done (run T P x))=keys :=
  Pair050.executed _

theorem lengthMap {α β : Type} (A : List α) (f : α → List β) (m : ℕ)
    (h : ∀ i, (f i).length=m) : (A.flatMap f).length=A.length*m := by
  induction A with
  | nil => simp
  | cons i l ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,Nat.add_mul,one_mul,add_comm]

theorem length (T : Outs n → List (Hold n)) (P : List (Outs n)) (x : MayBeAsked n) :
    (run T P x).length=count P.length x := by
  let E := endsAfter x.1.1 P
  let seq := reference n x.1.2.1 ++ x.1.2.2
  have a : E.length=x.1.1.length*P.length :=
    by
      unfold E endsAfter
      refine lengthMap _ _ _ (fun _ => ?_)
      exact List.length_map _
  have b : seq.length=x.1.2.1+x.1.2.2.length := by simp [seq,reference]
  rw [run,width]
  have c : (outputs T P x).length=E.length*(seq.length*E.length) := by
    unfold outputs endsOf
    refine lengthMap _ _ _ (fun e => ?_)
    refine lengthMap _ _ _ (fun _ => ?_)
    exact List.length_map _
  rw [c,a,b]; rfl

theorem oneQuestion (n : ℕ) : Nonempty (MayBeAsked n) :=
  ⟨⟨([[]],1,[]),by simp⟩⟩

theorem exactSize (T : Outs n → List (Hold n)) (P : List (Outs n)) :
    (run T P (witness n)).length = P.length * P.length * n := by
  rw [length]
  simp [count,witness]

theorem detectSize (hn : 0<n) (T : Outs n → List (Hold n)) (P Q : List (Outs n))
    (e : atEnd (run T P (witness n))=atEnd (run T Q (witness n))) : P.length=Q.length := by
  have h := ((equal _ _).mp e).1
  rw [exactSize,exactSize] at h
  have j := Nat.eq_of_mul_eq_mul_right hn h
  nlinarith

end Astra.Ask050
