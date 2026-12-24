/-
name: APFVoid_A_planned_history_shortened_by_skipping_vacant_visits_and_dropping_opposite_neighbours_is_the_shortest_with_its_reading_and_such_histories_are_told_apart_by_nothing_else
title: A planned history shortened by skipping vacant visits and dropping opposite neighbours is the shortest with its reading, and such histories are told apart by nothing else
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 050, which distinctions survive the held family comparison on 096 (Closet void/held-096), 23 December 2026, 19:31. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 update, minimal, shortest, exactProfile, execute, every.
note: The shortening is done before 096 is run and is not in its price. The list of visits is made from the held experiment and is not carried over by any one physical step. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AListOfPlannedVisitsShortenedByItsNeighboursAlone
import Theorems.Thm_APFVoid_Epsilon_times_the_reading_on_096_is_what_each_question_that_may_be_asked_is_paid_and_at_four_epsilon_the_unreduced_histories_tell_the_size_of_a_family_as_well

set_option autoImplicit false

noncomputable section

namespace Astra.Reduce050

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

open Balance046 (head bound nilVal)

open JointReading096 (unit)

theorem update (i : Tap) (s : Tape) (h : s.length=(val s).natAbs) :
    val (push i s)=unit (cell i)+val s ∧ (push i s).length=(val (push i s)).natAbs := by
  have a : unit (cell up)=1 := by decide +kernel
  have b : unit (cell down)= -1 := by decide +kernel
  have c : unit (cell rest)=0 := rfl
  have absIff (m : ℕ) (z : ℤ) : m=z.natAbs ↔ z=(m:ℤ) ∨ z= -(m:ℤ) := by omega
  rw [absIff] at h ⊢
  cases s with
  | nil => cases i <;> simp only [push,head,a,b,c,nilVal,List.length_nil,List.length_cons,Nat.cast_zero,Nat.cast_add,Nat.cast_one,true_and] <;> omega
  | cons j t =>
    have k := bound t
    cases i <;> cases j <;>
      simp only [push,head,a,b,c,List.length_cons,Nat.cast_add,Nat.cast_one,true_and] at h ⊢ <;> omega

theorem minimal (p : Tape) :
    val (trim p)=val p ∧ (trim p).length=(val p).natAbs := by
  induction p with
  | nil => simp [trim,nilVal]
  | cons i p ih =>
    have u := update i (trim p) (by rw [ih.1,ih.2])
    rw [trim,head,u.2,u.1,ih.1]
    exact ⟨rfl,rfl⟩

theorem shortest (p q : Tape) (h : val p=val q) : (trim p).length ≤ q.length := by
  rw [(minimal p).2,h]
  have b := bound q
  omega

theorem exactProfile (p q : Tape) : (∀ C, point C (done (trim p))=point C (done (trim q))) ↔
    val p=val q := by
  refine ⟨fun h => ?_,fun h => Link050.allBudgets ?_⟩
  · have a := ((equal _ _).mp (h 2)).2
    rwa [(minimal p).1,(minimal q).1] at a
  · rw [equal,(minimal p).1,(minimal q).1,(minimal p).2,(minimal q).2,h]
    exact ⟨rfl,rfl⟩

theorem execute (p : Tape) :
    Seeker.Persistence307.paid 1 Reopen096.hr source (done (trim p))
      (finalRoom ((trim p).map cell)) ∧ charge (done (trim p))=keys :=
  ⟨Lone096.paid _,(Lone096.endAt _).2⟩

theorem every (e : ℝ) (he : 0<e) (T : Outs n → List (Hold n)) (P Q : List (Outs n)) :
    follows e T P=follows e T Q ↔ ∀ x C, point C (done (trim (Ask050.run T P x)))=
      point C (done (trim (Ask050.run T Q x))) := by
  rw [funext_iff]
  exact forall_congr' (fun x => (Link050.scale e T he P Q x).trans (exactProfile _ _).symm)

end Astra.Reduce050
