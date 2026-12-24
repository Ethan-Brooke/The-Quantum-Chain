/-
name: APFVoid_The_histories_of_visits_are_told_apart_alike_before_the_closing_and_after_it_and_a_live_history_can_be_run_on_by_any_further_visits_on_the_same_keys
title: The histories of visits are told apart alike before the closing and after it, and a live history can be run on by any further visits on the same keys
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 047, the fourth cancellation and a physical way back on 096 (Closet void/division-096), 23 December 2026, 18:36. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 stable, complete, extend.
note: P10 is not claimed derived, and the original room is not identified with a context of P2. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheClassOfAHistoryOfVisitsBeforeItsClosing
import Theorems.Thm_APFVoid_Moving_an_unrecorded_cut_in_one_history_of_visits_leaves_the_same_word_and_so_every_paid_test_alike_and_a_relabelling_of_whole_readings_done_to_each_part_need_not
import Definitions.Def_APFVoid_TheClassOfAWordUnderEveryPaidContinuationOfItsWholeHistoryAndAHistoryCutInTwo

set_option autoImplicit false

noncomputable section

namespace Astra.Live047

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (keys Room)

open EmissionMultiplicity (source W)

open FourChecks096 (Trace Site a b c d allOnce)

open TwoInputs096 (Phase answer)

open JointReading096 (Family finalRoom measured unit)

open Diagonal096 (slots finished stage line)

open LiveRounds096 (three four visits block)

open Line096 (Line Try Pass stop obs arm pair enabled permits)

open LineWire096 (tab finish)

open JointFlight096 (Slot)

open JointReading096 (grid)

open Written096 (markedHere)

open Selected096 (Cut)

open Complete096 (input)

open SameStop096 (Ends)

open Lone096 (Tap Tape cell done val)

open Lone096.Tap

open Balance046 (same exactSame together stretch value rev opposite)

open ReturnPass096 (blank)

open Lone096 (play)

open Local046 (suffix)

open APFB01 (physicalClass PhysicalState)

open Divide047 (point atEnd equal)

open Balance046 (form shown bound)

open NativeGuard096 (data)

open Reopen096 (Live)

open Sweep096 (back)

open SingleReturn096 (single)

theorem stable (p : Tape) {s : Room} (h : Executes step (Lone096.beginWord) source s) :
    ∃ z, Live (play p) z (back single single) (p.map cell) ∧ data z=data s := by
  induction p with
  | nil =>
    obtain ⟨v,e⟩ := Lone096.start
    exact ⟨v,e,congrArg data ((Seeker.Pair083.reached83 _ e.1).symm.trans (Seeker.Pair083.reached83 _ h))⟩
  | cons i p ih =>
    obtain ⟨_,j,m⟩ := ih
    obtain ⟨z,w,e⟩ := Lone096.stepAt j i
    exact ⟨z,w,e.trans m⟩

theorem complete (p q : Tape) : live p=live q ↔ atEnd p=atEnd q := by
  constructor
  · intro e
    apply (Divide047.paid _ _ _).mpr
    intro g t
    rw [done,done,Word.append_assoc,Word.append_assoc]
    exact ((Divide047.paid _ _ _).mp e) (finish.append t)
  · intro e
    obtain ⟨s,h⟩ := Lone096.start
    obtain ⟨x,j,m⟩ := stable p h.1
    obtain ⟨y,k,n⟩ := stable q h.1
    have rooms : finalRoom (p.map cell)=finalRoom (q.map cell) := by
      rw [JointReading096.erased 2 four.ge,List.length_map,List.length_map]
      exact (equal _ _).mp e
    have fields := j.2.2.1.trans ((congrArg Prod.fst rooms).trans k.2.2.1.symm)
    have r : Seeker.Cells151.residual 2 x=Seeker.Cells151.residual 2 y := by
      apply (Seeker.Cells151.sameGrid 2 x y fields (Written096.three.le.trans (by rw [four];norm_num))).mpr
      exact ⟨fun i => (j.2.2.2.1 i).trans (k.2.2.2.1 i).symm,
        fun i => congrFun (m.trans n.symm) i⟩
    apply (Divide047.paid _ _ _).mpr
    intro g t
    rw [Written096.suffix j.1 j.2.1,Written096.suffix k.1 k.2.1,r]

theorem extend (p q : Tape) {s : Room} (h : Executes step (play p) source s) :
    ∃ z, Executes step (suffix q) s z ∧ charge (suffix q) ⊆ keys ∧
      Seeker.Persistence307.paid 1 Reopen096.hr source ((play p).append (suffix q)) z := by
  obtain ⟨z,k⟩ := Lone096.live (q++p)
  rw [Divide047.write] at k
  obtain ⟨y,b,g⟩ := (executes_append step _ _ _ _).mp k.1
  rw [(Seeker.Pair083.reached83 _ b).symm.trans (Seeker.Pair083.reached83 _ h)] at g
  have fee := k.2.1
  rw [charge_append] at fee
  exact ⟨z,g,by rw [←fee];exact Finset.subset_union_right,Reopen096.paid k⟩

end Astra.Live047
