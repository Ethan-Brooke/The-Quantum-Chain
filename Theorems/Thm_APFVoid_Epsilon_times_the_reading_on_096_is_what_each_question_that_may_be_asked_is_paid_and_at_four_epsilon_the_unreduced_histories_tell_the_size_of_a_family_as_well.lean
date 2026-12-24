/-
name: APFVoid_Epsilon_times_the_reading_on_096_is_what_each_question_that_may_be_asked_is_paid_and_at_four_epsilon_the_unreduced_histories_tell_the_size_of_a_family_as_well
title: Epsilon times the reading on 096 is what each question that may be asked is paid, and at four epsilon the unreduced histories tell the size of a family as well
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 reading, scale, every, full, allBudgets, remove.
note: The list of visits is made from the held experiment and is not carried over by any one physical step. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_Epsilon_times_the_reading_of_the_history_made_from_a_family_is_the_centred_bill_of_the_family_it_adds_over_families_and_an_opposite_pair_adds_nothing_to_it
import Theorems.Thm_APFVoid_A_question_that_may_be_asked_of_a_family_is_delivered_to_096_as_one_history_whose_length_is_the_number_of_its_comparisons_times_the_rings_so_its_length_tells_the_size
import Definitions.Def_APFVoid_EpsilonTimesTheSignedReadingOfTheHistoryMadeFromAFamily
import Definitions.Def_APFVoid_TheOutputsThatAQuestionThatMayBeAskedComparesTheHistoryThatDeliversThemAndItsLength

set_option autoImplicit false

noncomputable section

namespace Astra.Link050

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

variable (eps : ℝ) (T : Outs n → List (Hold n))

theorem reading (P : List (Outs n)) (x : MayBeAsked n) :
    follows eps T P x=eps * (val (Ask050.run T P x):ℝ) :=
  (Bill050.linked eps (Ask050.outputs T P x)).symm

theorem scale (he : 0<eps) (P Q : List (Outs n)) (x : MayBeAsked n) :
    follows eps T P x=follows eps T Q x ↔ val (Ask050.run T P x)=val (Ask050.run T Q x) := by
  rw [reading,reading]
  constructor
  · intro h
    exact_mod_cast mul_left_cancel₀ he.ne' h
  · intro h
    rw [h]

theorem every (he : 0<eps) (P Q : List (Outs n)) :
    follows eps T P=follows eps T Q ↔ ∀ x t, blank (done (t++Ask050.run T P x)) ↔
      blank (done (t++Ask050.run T Q x)) := by
  rw [funext_iff]
  exact forall_congr' (fun x => (scale eps T he P Q x).trans
    ((signed _ _).symm.trans (cancellation _ _)))

theorem full (he : 0<eps) (hn : 0<n) (P Q : List (Outs n)) :
    (∀ x, atEnd (Ask050.run T P x)=atEnd (Ask050.run T Q x)) ↔
      follows eps T P=follows eps T Q ∧ P.length=Q.length := by
  refine ⟨fun h => ⟨funext fun x => (scale eps T he P Q x).mpr
    ((equal _ _).mp (h x)).2, Ask050.detectSize hn T P Q (h _)⟩, ?_⟩
  rintro ⟨e,len⟩ x
  rw [equal,Ask050.length,Ask050.length,len]
  exact ⟨rfl,(scale eps T he P Q x).mp (congrFun e x)⟩

theorem allBudgets {p q : Tape} (e : atEnd p=atEnd q) (C : NNReal) :
    point C (done p)=point C (done q) := by
  have h : finalRoom (p.map cell)=finalRoom (q.map cell) := by
    rw [JointReading096.erased 2 four.ge,List.length_map,List.length_map]
    exact (equal _ _).mp e
  exact (Divide047.paid _ _ _).mpr (fun z =>
    SameStop096.same (Lone096.endAt _) (Lone096.endAt _) h C z)

theorem remove (hT : ∀ o, Tests (T o) o) (P Q : List (Outs n)) (o : Outs n) :
    follows eps T (P++o::(fun i => !o i)::Q)=follows eps T (P++Q) := by
  apply (they_are_enough eps T hT _ _).mpr
  apply fixed_by_the_number eps T hT
  rw [famNum_append,famNum_append]
  simp [famNum,the_reverse_reads_minus]

end Astra.Link050
