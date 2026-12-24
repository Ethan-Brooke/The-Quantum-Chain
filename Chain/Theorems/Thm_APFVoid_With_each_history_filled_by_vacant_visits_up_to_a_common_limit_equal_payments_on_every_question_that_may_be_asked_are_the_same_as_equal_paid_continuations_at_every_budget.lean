/-
name: APFVoid_With_each_history_filled_by_vacant_visits_up_to_a_common_limit_equal_payments_on_every_question_that_may_be_asked_are_the_same_as_equal_paid_continuations_at_every_budget
title: With each history filled by vacant visits up to a common limit, equal payments on every question that may be asked are the same as equal paid continuations at every budget
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 exactFill, executes, iffAll, deletion.
note: The limit is shared and fixed beforehand. The list of visits is made from the held experiment and is not carried over by any one physical step. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AHistoryFilledWithVacantVisitsUpToACommonLimit
import Theorems.Thm_APFVoid_Epsilon_times_the_reading_on_096_is_what_each_question_that_may_be_asked_is_paid_and_at_four_epsilon_the_unreduced_histories_tell_the_size_of_a_family_as_well

set_option autoImplicit false

noncomputable section

namespace Astra.Fill050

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

open Ask050 (count witness)

open Later048 (later time)

variable (eps : ℝ) (T : Outs n → List (Hold n))

theorem exactFill (b : ℕ) (P : List (Outs n)) (x : MayBeAsked n) (h : P.length ≤ b) :
    (filled T b P x).length=Ask050.count b x ∧
    val (filled T b P x)=val (Ask050.run T P x) := by
  refine ⟨?_,(time _ _).2⟩
  rw [filled,(time _ _).1,Nat.sub_add_cancel]
  rw [Ask050.length]
  dsimp only [Ask050.count]
  gcongr

theorem executes (b : ℕ) (P : List (Outs n)) (x : MayBeAsked n) :
    Seeker.Persistence307.paid 1 Reopen096.hr source (done (filled T b P x))
      (finalRoom ((filled T b P x).map cell)) ∧ charge (done (filled T b P x))=keys :=
  ⟨Lone096.paid _,(Lone096.endAt _).2⟩

theorem iffAll (he : 0<eps) (b : ℕ) (P Q : List (Outs n)) (h : P.length ≤ b) (k : Q.length ≤ b) :
    follows eps T P=follows eps T Q ↔ ∀ x C, point C (done (filled T b P x))=
      point C (done (filled T b Q x)) := by
  have eq : ∀ x, atEnd (filled T b P x)=atEnd (filled T b Q x) ↔
      follows eps T P x=follows eps T Q x := by
    intro x
    rw [equal,(exactFill T b P x h).1,(exactFill T b Q x k).1,
      (exactFill T b P x h).2,(exactFill T b Q x k).2,Link050.scale eps T he]
    simp
  exact ⟨fun f x => Link050.allBudgets ((eq x).mpr (congrFun f x)),
    fun g => funext fun x => (eq x).mp (g x 2)⟩

theorem deletion (hT : ∀ o, Tests (T o) o) (P Q : List (Outs n)) (o : Outs n)
    (x : MayBeAsked n) (C : NNReal) :
    point C (done (Ask050.run T (P++o::(fun i => !o i)::Q) x))=
      point C (done (filled T (P.length+Q.length+2) (P++Q) x)) := by
  apply Link050.allBudgets
  have k : (P++Q).length ≤ P.length+Q.length+2 := by simp
  rw [equal,Ask050.length,(exactFill T _ _ x k).1,(exactFill T _ _ x k).2]
  refine ⟨congrArg (fun m => Ask050.count m x) (by simp only [List.length_append,List.length_cons]; omega),?_⟩
  exact (Link050.scale 1 T (by norm_num) _ _ x).mp (congrFun (Link050.remove 1 T hT P Q o) x)

end Astra.Fill050
