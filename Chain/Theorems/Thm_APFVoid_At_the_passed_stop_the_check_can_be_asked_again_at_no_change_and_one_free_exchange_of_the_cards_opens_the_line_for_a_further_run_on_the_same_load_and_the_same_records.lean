/-
name: APFVoid_At_the_passed_stop_the_check_can_be_asked_again_at_no_change_and_one_free_exchange_of_the_cards_opens_the_line_for_a_further_run_on_the_same_load_and_the_same_records
title: At the passed stop the check can be asked again at no change and one free exchange of the cards opens the line for a further run on the same load and the same records
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 045, the fourth nought and a single turned pair on 096 (Closet void/fourth-096), 23 December 2026, 17:14. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 paid, launched, next, current, checked, reopen, control, close, pass.
note: P10 is not claimed derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ALiveRunOfTheOriginalLineTheQuestionOfTheStopAndTheExchangeThatOpensItAgain
import Theorems.Thm_APFVoid_The_original_directed_run_of_meetings_can_be_said_without_its_clearing_and_when_its_stop_test_passes_each_pair_has_been_met_once_and_the_cards_lie_the_other_way_round
import Definitions.Def_APFVoid_TheMeetingsOfARunBeforeItsClearingAndTheCardsTheOtherWayRound

set_option autoImplicit false

noncomputable section

namespace Astra.Reopen096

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

open Sweep096 (back path)

open NativeGuard096 (ask output data)

open LineWire096 (halt)

open PassBy096 (move)

theorem paid {w s t l} (h : Live w s t l) :
    Seeker.Persistence307.paid 1 hr source w s :=
  Seeker.Persistence307.budget le_rfl _ h.1 (Spent096.task h.2.2.1 h.2.2.2.1 _ _) h.2.1

theorem launched (x y : Family) :
    Live (Once096.launch x y) (Once096.live x y) (input x y) [] := by
  have h := Once096.once x y
  exact ⟨h.1,h.2.1,h.2.2.1,Written096.drawn _ _,h.2.2.2⟩

theorem next {w s t l} (h : Live w s t l) {v : W} {z : Room} {u r}
    (go : Executes step v s z) (fee : charge v ⊆ keys) (k : Cut z u r) :
    Live (w.append v) z u r :=
  ⟨(executes_append step _ _ _ _).mpr ⟨_,h.1,go⟩,
    by rw [charge_append,h.2.1,Finset.union_eq_left.mpr fee],k⟩

theorem current {w s t l} (h : Live w s t l) :
    InClass 1 gTwo source ⟨gTwo,w.append askStop⟩ ↔ stop t=true := by
  rw [LiveRounds096.scope h.1 h.2.1 1 three.ge (by rw [three]; norm_num),
    and_iff_left (show charge askStop ⊆ keys from NativeGuard096.fee _ _)]
  have e : halt (data s)=stop t := congrArg stop h.2.2.2.2
  exact ⟨fun ⟨z,go⟩ => e.symm.trans ((NativeGuard096.law _ _ _ _).mp go).1,
    fun yes => ⟨_,(NativeGuard096.law _ _ _ _).mpr ⟨e.trans yes,rfl⟩⟩⟩

theorem checked {w s x y l} (h : Live w s (back x y) l) :
    Live (w.append askStop) (sampled s) (back x y) l ∧ data (sampled s)=data s := by
  have yes : halt (data s)=true := (congrArg stop h.2.2.2.2).trans rfl
  have d : data (sampled s)=data s := (NativeGuard096.writes halt id s).1
  refine ⟨next h ((NativeGuard096.law _ _ _ _).mpr ⟨yes,rfl⟩)
    (NativeGuard096.fee _ _) ⟨h.2.2.1,?_,?_⟩,d⟩
  · exact fun i => (NativeGuard096.reads halt s).trans yes
  · exact (congrArg LineWire096.unpack d).trans h.2.2.2.2

theorem reopen {w s x y l} (h : Live w s (back x y) l) :
    Live (w.append flipWord) (flipped s) (input x y) l := by
  have k := PassBy096.moveOn s h.2.2.2.1
  have r := Shield096.literal move s
  exact next h r.1 (by rw [flipWord,Shield096.free]; exact Finset.empty_subset _)
    ⟨r.2.1.trans h.2.2.1,k.2.2,k.2.1.trans (congrArg PassBy096.swap h.2.2.2.2)⟩

theorem control {w s x y l} (h : Live w s (back x y) l) :
    let v := w.append askStop
    let u := v.append flipWord
    Seeker.Persistence307.paid 1 hr source v (sampled s) ∧
    Seeker.Persistence307.paid 1 hr source u (flipped (sampled s)) ∧
    charge flipWord=∅ ∧ (flipped (sampled s)).1=(sampled s).1 ∧
    (flipped (sampled s)).2.1=(sampled s).2.1 ∧
    InClass 1 gTwo source ⟨gTwo,v.append askStop⟩ ∧
    ¬InClass 1 gTwo source ⟨gTwo,u.append askStop⟩ := by
  have k := (checked h).1
  have r := reopen k
  have e := Shield096.literal move (sampled s)
  exact ⟨paid k,paid r,Shield096.free _,e.2.1,e.2.2,(current k).mpr rfl,
    fun z => Bool.false_ne_true ((current r).mp z)⟩

theorem close {w s x y l} (h : Live w s (back x y) l) :
    Ends (w.append finish) l := by
  have m : (s.1,EmissionMultiplicity.kept.2)=finalRoom l :=
    Prod.ext h.2.2.1 (ContactRun096.booked l).symm
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,h.1,
      (LineWire096.endTest _ _).mpr ⟨(congrArg stop h.2.2.2.2).trans rfl,m.symm⟩⟩,
    by rw [charge_append,h.2.1,Finset.union_eq_left.mpr LineWire096.endFee]⟩

theorem pass {w s x y l p e} (h : Live w s (input x y) l) (plan : Pass (input x y) p e) :
    ∃ z, Live (w.append (path p)) z (back x y) (slots block x y ++ l) := by
  obtain ⟨z,k,a⟩ := Sweep096.sweep plan h.2.2
  exact ⟨z,next h k (Sweep096.fee _) a⟩

end Astra.Reopen096
