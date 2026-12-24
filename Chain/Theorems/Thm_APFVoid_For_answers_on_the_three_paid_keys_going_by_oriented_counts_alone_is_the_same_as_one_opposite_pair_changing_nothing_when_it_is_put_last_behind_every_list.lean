/-
name: APFVoid_For_answers_on_the_three_paid_keys_going_by_oriented_counts_alone_is_the_same_as_one_opposite_pair_changing_nothing_when_it_is_put_last_behind_every_list
title: For answers on the three paid keys going by oriented counts alone is the same as one opposite pair changing nothing when it is put last behind every list
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 same, parity, signed, matchLength, fixed, criterion.
note: It is one fixed pair behind all lists and not one trial. That such an answer is the one a merge owes is not shown. The word is put in once, before the last member, and is the same for all that is compared. The list of visits is made from the held experiment. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AListWithAReadingAndItsOppositePutBeforeItAndAnAnswerToTheInterruptedHistory
import Theorems.Thm_APFVoid_For_families_of_one_size_on_held_rings_and_one_number_such_an_answer_is_one_answer_for_every_first_comparison_and_for_every_later_question_that_may_be_asked
import Definitions.Def_APFVoid_TheHistoryOfAListOfReadingsInterruptedOnceBeforeItsLastMember

set_option autoImplicit false

noncomputable section

namespace Astra.Neutral051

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

open APFSib.K2OnTheOccupant

open Pair050 (line row)

open Family051 (experiment made)

variable {n : ℕ} {Y : Type*}

theorem same (o : Outs n) (P : List (Outs n)) : famNum (pair o P)=famNum P := by
  simp [pair,famNum,the_reverse_reads_minus]

theorem parity (P : List (Outs n)) (i : Fin n × Bool) :
    ∃ k : ℤ, oriented P i=(P.length:ℤ)+2*k := by
  induction P with
  | nil => exact ⟨0,by simp [oriented]⟩
  | cons x l ih =>
    obtain ⟨k,e⟩ := ih
    have t : oriented (x::l) i=(if x i then 1 else -1)+oriented l i := rfl
    rw [t,e,List.length_cons]
    cases x i
    · exact ⟨k-1,by simp; omega⟩
    · exact ⟨k,by simp; omega⟩

theorem signed (P Q : List (Outs n)) (e : famNum P=famNum Q) :
    val (line P)=val (line Q) := by
  have h := (same_counts_iff_same_number _ _).mpr e
  have a : Bill050.read 1 P=Bill050.read 1 Q := by
    rw [Bill050.linked,Bill050.linked,familyReading,familyReading]
    simp only [h]
  unfold Bill050.read at a
  rw [one_mul,one_mul] at a
  exact_mod_cast a

theorem matchLength (hn : 0<n) (o : Outs n) (D : List (Outs n) → Y)
    (clear : ∀ P, D (pair o P)=D P)
    (P Q : List (Outs n)) (h : famNum P=famNum Q) (le : P.length ≤ Q.length) :
    ∃ L, D L=D P ∧ famNum L=famNum P ∧ L.length=Q.length := by
  let i : Fin n × Bool := (⟨0,hn⟩,false)
  have e := (same_counts_iff_same_number _ _).mpr h i
  obtain ⟨a,r⟩ := parity P i
  obtain ⟨b,s⟩ := parity Q i
  have k : ∃ m : ℕ, P.length+2*m=Q.length := ⟨(a-b).toNat,by omega⟩
  obtain ⟨m,t⟩ := k
  have grow (j : ℕ) : ∃ L, D L=D P ∧ famNum L=famNum P ∧ L.length=P.length+2*j := by
    induction j with
    | zero => exact ⟨P,rfl,rfl,by omega⟩
    | succ j ih =>
      obtain ⟨L,x,y,z⟩ := ih
      exact ⟨pair o L,(clear L).trans x,(same o L).trans y,
        by rw [pair,List.length_cons,List.length_cons];omega⟩
  rw [←t]
  exact grow m

theorem fixed (w : W) (pay : charge w ⊆ keys) (A : W → Y) (k : Swap051.reads A)
    (go : ∀ P : List (Outs n), made w P) (o : Outs n)
    (clear : ∀ P, answer w A (pair o P)=answer w A P)
    (P Q : List (Outs n)) (len : P.length=Q.length) (e : famNum P=famNum Q) :
    answer w A P=answer w A Q := by
  rcases Exclude051.either w pay with wiped|good
  · rw [←clear P,←clear Q]
    exact Swap051.fixed wiped k (line ((fun i => !o i)::P)) (line ((fun i => !o i)::Q)) (row o)
  · have j : atEnd (line P)=atEnd (line Q) := by
      rw [equal,Pair050.width,Pair050.width,len]
      exact ⟨rfl,signed _ _ e⟩
    cases P with
    | nil =>
      cases Q with
      | nil => rfl
      | cons => simp at len
    | cons a P =>
      cases Q with
      | nil => simp at len
      | cons b Q =>
        exact k _ _ (good (line P) (row a) (line Q) (row b) (go (a::P)) (go (b::Q)) j)

theorem criterion (hn : 0<n) (w : W) (pay : charge w ⊆ keys) (A : W → Y)
    (k : Swap051.reads A) (go : ∀ P : List (Outs n), made w P) (o : Outs n) :
    (∀ P Q : List (Outs n), famNum P=famNum Q → answer w A P=answer w A Q) ↔
    (∀ P, answer w A (pair o P)=answer w A P) := by
  refine ⟨fun h P => h _ _ (same o P),fun clear => ?_⟩
  have forward (P Q : List (Outs n)) (h : famNum P=famNum Q) (le : P.length ≤ Q.length) :
      answer w A P=answer w A Q := by
    obtain ⟨L,t,j,s⟩ := matchLength hn o (answer w A) clear P Q h le
    exact t.symm.trans (fixed w pay A k go o clear L Q s (j.trans h))
  intro P Q h
  rcases le_total P.length Q.length with a|a
  · exact forward _ _ h a
  · exact (forward _ _ h.symm a).symm

end Astra.Neutral051
