/-
name: APFVoid_Every_run_of_any_number_of_meetings_keeps_the_whole_task_at_three_records_and_at_three_units_no_later_word_at_any_meeting_tells_one_number_of_meetings_from_another
title: Every run of any number of meetings keeps the whole task at three records, and at three units no later word at any meeting tells one number of meetings from another
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 043 and 044, repetition from one load and which meetings the cancellations can count on 096 (Closet void/reach-096 and void/open-096), 23 December 2026, 16:27 and 16:47. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 task, service, memory, liveTests, terminal: once cleared, below four units all agree, and from four on they agree just when the rooms are the same.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhenTwoWordsLeaveTheSamePaidFutures
import Theorems.Thm_APFVoid_Two_rooms_with_the_same_book_and_marks_and_fields_of_the_same_evenness_on_each_axis_answer_every_word_on_the_three_spent_records_alike
import Definitions.Def_APFVoid_TheSeedOfALoadOnOneAxis

set_option autoImplicit false

noncomputable section

namespace Astra.Spent096

open APFPaper1.Continuation APFOne APFPaper6

open OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Cells151 (residual)

open EmissionMultiplicity (source kept W)

open JointReading096 (Family finalRoom)

open JointFlight096 (Slot code)

open Diagonal096 (line stage slots finished)

open FourChecks096 (Trace)

open Written096 (markedHere suffix)

open LapTests096 (coordinates)

open NativeGuard096 (data)

open LiveRounds096 (scope)

open SameStop096 (Ends)

theorem task {x : Room} {l : List Slot} (grid : x.1=(finalRoom l).1)
    (marks : markedHere x) (C : NNReal) (hr : Respects C) :
    Seeker.Return.satisfies C hr x := by
  have pair : x.1.1 (TiedGrid.pairRec (0,0) TicksBeforePair.site false)=true := by
    rw [grid,coordinates]
    rfl
  have sides (i) : (dMarksTwo i).val x = true := by
    change (LawsOfForm.value (x.2.1 i) || _) = true
    rw [marks i]; rfl
  intro d hd
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hd
  rcases Finset.mem_insert.mp hv with eq | more
  · subst v; exact pair
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp more; exact sides i

theorem service {C : NNReal} (hc : 1≤C) (hr : Respects C)
    (p : Trace) (a b : Family) :
    Seeker.Persistence307.paid C hr source (line p a b) (stage p a b) ∧
    Seeker.Persistence307.paid C hr source (finished p a b) (finalRoom (slots p a b)) := by
  have k := Diagonal096.prefixAt a b p
  have t := Diagonal096.completes p a b
  refine ⟨Seeker.Persistence307.budget hc hr k.1 (task k.2.2.1 k.2.2.2.1 _ _) k.2.1,
    Seeker.Persistence307.budget hc hr t.1 (task (l:=slots p a b) rfl ?_ _ _) t.2⟩
  unfold markedHere
  rw [ContactRun096.booked]
  exact Written096.initial

theorem memory (p : Trace) (a b : Family) : data (stage p a b)=data (Once096.live a b) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    let t := Complete096.input a b
    let u := Line096.arm (Selected096.contact i t)
    let x := stage p a b
    have k := NativeGuard096.writes (Selected096.guard i u) id x
    have h := (Selected096.fly (Line096.waitFor u) _ _ k.2).2
    change data (ContactRun096.shift (Line096.waitFor u) (NativeGuard096.output (Selected096.guard i u) id x)) = _
    unfold data
    rw [h]
    exact k.1.trans ih

theorem liveTests (C : NNReal) (lo : 3≤cap C gTwo) (hi : cap C gTwo<4)
    (p q : Trace) (a b : Family) {g : Ctx} (u : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(line p a b).append u⟩ ↔
      InClass C gTwo source ⟨g,(line q a b).append u⟩ := by
  have x := Diagonal096.prefixAt a b p
  have y := Diagonal096.prefixAt a b q
  let mid : Room := ((stage q a b).1,(stage p a b).2)
  have eq : residual C mid=residual C (stage q a b) := by
    apply (Seeker.Cells151.sameGrid C mid (stage q a b) rfl (Written096.three.le.trans lo)).mpr
    exact ⟨fun i => (x.2.2.2.1 i).trans (y.2.2.2.1 i).symm,
      fun j => congrFun ((memory p a b).trans (memory q a b).symm) j⟩
  rw [scope (w:=line p a b) (s:=stage p a b) x.1 x.2.1 C lo hi,suffix (w:=line q a b) (s:=stage q a b) y.1 y.2.1,←eq]
  change _ ↔ ((∃ z, Executes step u mid z) ∧ ((↑(keys ∪ charge u).card : NNReal) ≤ cap C gTwo))
  have cost : ((↑(keys ∪ charge u).card : NNReal) ≤ cap C gTwo) ↔ charge u ⊆ keys := by
    rw [←Seeker.Before117.paidKeys _ _ x.2.1,OccupiedFlight.charge_append,x.2.1]
    constructor
    · intro h
      have h' : (keys ∪ charge u).card < 4 := by exact_mod_cast lt_of_le_of_lt h hi
      omega
    · intro h; exact le_trans (by exact_mod_cast h : ((keys ∪ charge u).card : NNReal) ≤ 3) lo
  rw [cost]
  apply and_congr_left
  intro pay
  have left : (stage p a b).1=(finalRoom (slots p a b)).1 := x.2.2.1
  have right : mid.1=(finalRoom (slots q a b)).1 := y.2.2.1
  rw [coordinates] at left right
  have el := LapTests096.even (slots p a b)
  have er := LapTests096.even (slots q a b)
  exact LapTests096.response (stage p a b) mid _ _ _ _ (congrArg Prod.snd left)
    (congrArg Prod.snd right) ((congrArg Prod.fst left).trans (congrArg Prod.fst right).symm) rfl
    (el.1.trans er.1.symm) (el.2.trans er.2.symm) u pay

theorem terminal {w v : W} {l r : List Slot} (h : Ends w l) (k : Ends v r)
    (C : NNReal) (lo : 3≤cap C gTwo) :
    same C w v ↔ cap C gTwo<4 ∨ finalRoom l=finalRoom r := by
  by_cases hi : cap C gTwo<4
  · refine iff_of_true ?_ (.inl hi)
    intro g u
    rw [scope h.1 h.2 C lo hi,scope k.1 k.2 C lo hi]
    exact and_congr_left (LapTests096.all l r u)
  · rw [or_iff_right hi]
    constructor
    · intro eq
      apply (JointReading096.allTests C (le_of_not_gt hi) l r).mp
      intro g u
      exact (SameStop096.same h (JointFlight096.whole l) rfl C u).symm.trans
        ((eq u).trans (SameStop096.same k (JointFlight096.whole r) rfl C u))
    · exact fun e _ u => SameStop096.same h k e C u

end Astra.Spent096
