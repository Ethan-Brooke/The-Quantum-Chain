/-
name: APFVoid_A_completed_reading_sent_ring_by_ring_to_contacts_of_096_two_marked_outputs_forward_two_unmarked_back_and_a_split_vacant_reads_as_its_marked_outputs_less_its_rings
title: A completed reading sent ring by ring to contacts of 096, two marked outputs forward, two unmarked back and a split vacant, reads as its marked outputs less its rings
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 price, sum, single, width, join, reversed, executed, extension.
note: The list of visits is made from the held experiment and is not carried over by any one physical step. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARingOfACompletedReadingAsOneContactOf096AndAListOfReadingsAsAHistory
import Theorems.Thm_APFVoid_One_common_word_on_the_three_paid_keys_hides_every_difference_of_the_finished_histories_or_none_and_with_the_references_lined_up_the_signed_readings_are_the_whole_numbers
import Theorems.Thm_APFBuilder_On_the_questions_that_may_be_asked_families_of_one_number_are_one_object_the_places_runs_of_hops_reach_on_held_rings_are_the_grid_and_none_is_paid_less_than_nought
import Definitions.Def_APFVoid_TwoHistoriesThatAgreeOnceVacantVisitsHaveLinedTheirReferencesUp
import Definitions.Def_APFBuilder_AQuestionThatMayBeAskedAndWhatCanFollowAFamilyOfReadingsAndThePlaceARunOfHopsReachesOnSuchQuestions

set_option autoImplicit false

noncomputable section

namespace Astra.Pair050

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

variable {n : ℕ}

theorem price (x y : Bool) :
    JointReading096.unit (cell (tap x y)) =
      (if x then (1 : ℤ) else 0) + (if y then 1 else 0) - 1 := by
  cases x <;> cases y <;> decide +kernel

theorem sum {α : Type} (f : α → Tap) (l : List α) :
    val (l.map f) = (l.map fun x => JointReading096.unit (cell (f x))).sum := by
  induction l with
  | nil => exact Balance046.nilVal
  | cons i l ih => rw [List.map_cons,Balance046.head,ih,List.map_cons,List.sum_cons]

theorem single (o : Outs n) : val (row o) = (marked o).card - (n:ℤ) := by
  have h : val (row o) = ∑ i : Fin n, JointReading096.unit (cell (signs o i)) := by
    have x := sum (signs o) (List.ofFn id)
    simp only [List.map_ofFn,Function.comp_id] at x
    rw [row,x,Fin.sum_ofFn]
  have k : ((marked o).card : ℤ) =
      ∑ i : Fin n, ((if o (i,false) then (1:ℤ) else 0) + (if o (i,true) then 1 else 0)) := by
    change ((Finset.univ.filter (fun i : Fin n × Bool => o i=true)).card : ℤ)=_
    rw [←Finset.sum_boole,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.sum_bool,add_comm]
  rw [h,k]
  simp [signs,price,Finset.sum_sub_distrib]

theorem width (P : List (Outs n)) : (line P).length=P.length*n := by
  induction P with
  | nil => simp [line]
  | cons o P ih =>
    change (row o ++ line P).length=_
    rw [List.length_append,ih,List.length_cons,Nat.add_mul]
    simp [row,Nat.add_comm]

theorem join (P Q : List (Outs n)) : line (P++Q)=line P++line Q := List.flatMap_append

theorem reversed (o : Outs n) : val (row (fun i => !o i))= -val (row o) := by
  have k : ∀ z : Outs n, val (row z) = ∑ i : Fin n, JointReading096.unit (cell (signs z i)) := by
    intro z
    have x := sum (signs z) (List.ofFn id)
    simp only [List.map_ofFn,Function.comp_id] at x
    rw [row,x,Fin.sum_ofFn]
  rw [k,k,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold signs
  rw [price,price]
  cases a : o (i,false) <;> cases b : o (i,true) <;> norm_num [a,b]

theorem executed (P : List (Outs n)) :
    Seeker.Persistence307.paid 1 Reopen096.hr source (done (line P)) (finalRoom ((line P).map cell)) ∧
    charge (done (line P))=keys := ⟨Lone096.paid _,(Lone096.endAt _).2⟩

theorem extension (P Q : List (Outs n)) :
    play (line (P++Q))=(play (line Q)).append (Local046.suffix (line P)) := by
  rw [join,Divide047.write]

end Astra.Pair050
