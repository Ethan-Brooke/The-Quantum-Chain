/-
name: APFVoid_The_signal_of_the_finished_comparison_on_096_less_its_reference_passes_the_test_of_the_opposite_pair_and_the_reference_alone_does_not_as_it_grows_by_eight_for_each_ring
title: The signal of the finished comparison on 096 less its reference passes the test of the opposite pair and the reference alone does not, as it grows by eight for each ring
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 051, can an earlier answer survive the last member of a merge on 096 (Closet void/early-096), 23 December 2026, 20:03, in the layout of its Standalone051. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 see, natural, original, ready, both, opposite, sharp.
note: The word is put in once, before the last member, and is the same for all that is compared. The list of visits is made from the held experiment. No count changes. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_NoWordPutInTheReferenceThatAWordReachesAndItsSignalLessThat
import Theorems.Thm_APFVoid_For_answers_on_the_three_paid_keys_going_by_oriented_counts_alone_is_the_same_as_one_opposite_pair_changing_nothing_when_it_is_put_last_behind_every_list
import Definitions.Def_APFVoid_AListWithAReadingAndItsOppositePutBeforeItAndAnAnswerToTheInterruptedHistory

set_option autoImplicit false

noncomputable section

namespace Astra.Control051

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

open Pair050 (line row)

open LevelTrial096 (portsOf edges)

open Family051 (experiment made)

open Neutral051 (answer)

open ReturnPass096 (blank)

variable {n : ℕ}

theorem see (w v : W) (h : point 2 w=point 2 v) : portsOf w=portsOf v := by
  funext way
  ext i
  simp only [portsOf,Set.mem_ofPred_eq]
  exact exists_congr (fun _ => ((Divide047.paid _ _ _).mp h) _)

theorem natural : Swap051.reads test ∧ Swap051.reads ref := by
  constructor <;> intro w v h
  · unfold test ref
    rw [see w v (h 2)]
  · unfold ref
    rw [see w v (h 2)]

theorem original (P : List (Outs n)) : experiment noStep P=done (line P) := by
  cases P with
  | nil => rfl
  | cons o P =>
    change (play (line P)).append (Tail051.move (row o))=done (row o++line P)
    exact Tail051.word _ _

theorem ready (P : List (Outs n)) : made noStep P := by
  rw [made,original]
  exact ⟨_,(Lone096.endAt _).1⟩

theorem both (P : List (Outs n)) :
    answer noStep test P=2*val (line P) ∧ answer noStep ref P=2+4*(P.length*n) := by
  have k := edges (Lone096.endAt (line P))
  have h := k.2.2
  unfold answer test ref
  rw [original,k.1.csSup_eq,k.2.1.csSup_eq,List.length_map,Pair050.width]
  rw [List.length_map,Pair050.width] at h
  unfold val
  refine ⟨?_,rfl⟩
  rw [h]
  push_cast
  ring

theorem opposite (o : Outs n) (P : List (Outs n)) :
    answer noStep test (Neutral051.pair o P)=answer noStep test P ∧
    answer noStep ref (Neutral051.pair o P)=answer noStep ref P+8*n := by
  rw [(both _).1,(both _).1,(both _).2,(both _).2]
  have a : val (line (Neutral051.pair o P))=val (line P) := Bill050.opposite o [] P
  rw [a,Neutral051.pair,List.length_cons,List.length_cons]
  exact ⟨rfl,by ring⟩

theorem sharp (hn : 0<n) (o : Outs n) :
    (∀ P Q : List (Outs n), famNum P=famNum Q → answer noStep test P=answer noStep test Q) ∧
    ¬(∀ P Q : List (Outs n), famNum P=famNum Q → answer noStep ref P=answer noStep ref Q) := by
  have pay : charge noStep ⊆ keys := Finset.empty_subset _
  refine ⟨(Neutral051.criterion hn noStep pay test natural.1 ready o).mpr
    (fun P => (opposite o P).1),fun h => ?_⟩
  have e := (Neutral051.criterion hn noStep pay ref natural.2 ready o).mp h []
  rw [(opposite o []).2] at e
  omega

end Astra.Control051
