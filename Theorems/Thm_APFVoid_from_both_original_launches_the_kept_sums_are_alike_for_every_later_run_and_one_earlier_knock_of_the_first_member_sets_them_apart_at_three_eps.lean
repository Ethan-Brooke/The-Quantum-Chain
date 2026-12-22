/-
name: APFVoid_from_both_original_launches_the_kept_sums_are_alike_for_every_later_run_and_one_earlier_knock_of_the_first_member_sets_them_apart_at_three_eps
title: From both original launches the kept sums are alike for every later run, and one earlier knock of the first member sets them apart at three eps
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange and the cancellation it leaves, Closet de82b6d55, void/exchange-cancellation-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. readCarry: one fixed question of the kept room, answered yes in either polarity at 3 eps.
 2. stepTest: with the two members set alike, the two histories have every later run alike. With the first member knocked once beforehand, the one
    question tells them apart, and each answer is a paid run at 3 eps.
 3. original: both launches of 316 reach that setting.
note: So this keeper does not respect an earlier knock of one member. It is a trial in the original room. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheQuestionOfTheKeptTopLeftEntry
import Theorems.Thm_APFVoid_the_keeper_of_an_array_with_its_exchange_added_leaves_the_two_reference_sums_alike_for_every_later_run_when_those_sums_agree
import Definitions.Def_APFVoid_TheHistoryThatKeepsAnArrayWithItsExchangeAdded

set_option autoImplicit false

namespace Astra.ExchangeCancel316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Meet317

open Seeker.Dispatch (Room)

open Seeker.Knock132 Seeker.Self232 Seeker.Sheet222 Seeker.Keep233

open APFSib.JointSheets APFSib.TwoSums

open Astra.Cancel316 Astra.SumKeeper316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

-- Positive alternatives for the saved high positive digit of the top-left entry.

theorem readCarry (p : paid C hr x w s) (book : booked s) (o : Bool) :
    let t := runAt showCarry (kept o s)
    let v := (history w o).append (wireAt showCarry)
    ∀ d, (InClass C gTwo x ⟨gTwo,v.append (read d)⟩ ↔ d = decide (number o s 0 0 = 4)) ∧
      (d = decide (number o s 0 0 = 4) →
        Seeker.Persistence307.paid C hr x (v.append (read d)) (seen d t) ∧
        ∀ ε, Seeker.Price086.bill86 ε (v.append (read d))=3*ε) := by
  intro t v d
  obtain ⟨q,h⟩ := keeps p book o
  have a := applyWire q showCarry (fun _ => rfl)
  have b : see (kept o s) (tap 2 0 0) = decide (number o s 0 0 = 4) := by
    have tapVal := congrArg value (APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell
      APFMark.Inside.twoModulators.dims (kept o s).2 (slot 2 0 0))
    exact tapVal.trans (h (slot 2 0 0))
  have atFlag : lit t d = true ↔ d = decide (number o s 0 0 = 4) := by
    cases d
    · change (! see (kept o s) (tap 2 0 0)) = true ↔ _
      rw [b]; cases decide (number o s 0 0 = 4) <;> decide
    · change see (kept o s) (tap 2 0 0) = true ↔ _
      rw [b,eq_comm]
  refine ⟨((askFlag a d).1).trans atFlag,?_⟩
  intro e
  have yes := (askFlag a d).2 (atFlag.mpr e)
  exact ⟨yes,yes.2.2.2.2.1⟩

theorem atSigns (o : Bool) (s : Room) :
    number o s = sym (if o then offerDiff (signAt s 0) (signAt s 1) else 0) := by
  cases o
  · simp [number,Cancel316.residual,turned]
  · unfold number offerDiff; rw [raw]; rfl

-- The source step is Seeker's original single-member knock, before either branch.

theorem stepTest (p : paid C hr x w s) (book : booked s)
    (l : signAt s 0=(true,true)) (r : signAt s 1=(true,true)) :
    (∀ {k : Ctx} (u : Word Fr gTwo k), InClass C gTwo x ⟨k,(history w false).append u⟩ ↔
      InClass C gTwo x ⟨k,(history w true).append u⟩) ∧
    ∀ o, let h := history (w.append (nativeWord 0)) o
      let t := runAt showCarry (kept o (after 0 s))
      (∀ d, InClass C gTwo x ⟨gTwo,h.append (askCarry d)⟩ ↔ d=o) ∧
      Seeker.Persistence307.paid C hr x (h.append (askCarry o)) (seen o t) ∧
      ∀ ε, Seeker.Price086.bill86 ε (h.append (askCarry o))=3*ε := by
  have same : number false s = number true s := by rw [atSigns,atSigns,l,r]; decide
  refine ⟨fun {_} => common p book same,?_⟩
  intro o h t
  have n := turnPaid p 0
  have val : decide (number o (after 0 s) 0 0 = 4) = o := by
    rw [atSigns,signTurn s p.2.2.1.2.2 0,signOther s 0 1 (by decide),l,r]
    cases o <;> decide
  have reads := readCarry n (show booked (after 0 s) from book) o
  change ∀ d, _ at reads
  refine ⟨?_,?_⟩
  · intro d
    rw [show h.append (askCarry d) = (h.append (wireAt showCarry)).append (read d) from
      (Word.append_assoc _ _ _).symm]
    exact (reads d).1.trans (by rw [val])
  · rw [show h.append (askCarry o) = (h.append (wireAt showCarry)).append (read o) from
      (Word.append_assoc _ _ _).symm]
    exact (reads o).2 val.symm

open Seeker.Domain089 (serveThenSettle89 afterService89)

open Seeker.Pair083 (named83)

open Astra.Launch316

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := Seeker.Source241.initial (realInput side)
    ∃ (w : Local) (s : Room), paid C hr x w s ∧
      (∀ {k : Ctx} (u : Word Fr gTwo k), InClass C gTwo x ⟨k,(history w false).append u⟩ ↔
        InClass C gTwo x ⟨k,(history w true).append u⟩) ∧
      ∀ o, let h := history (w.append (nativeWord 0)) o
        let t := runAt showCarry (kept o (after 0 s))
        (∀ d, InClass C gTwo x ⟨gTwo,h.append (askCarry d)⟩ ↔ d=o) ∧
        Seeker.Persistence307.paid C hr x (h.append (askCarry o)) (seen o t) ∧
        ∀ ε, Seeker.Price086.bill86 ε (h.append (askCarry o))=3*ε := by
  intro x
  let a : ℤ := if side then -1 else 1
  have start := (launch C hc hr a 0 (-a) 0).2
  obtain ⟨w,s,p,g,l,r,_⟩ := sixteen start (true,true) (true,true)
  have book : booked s := by unfold booked; rw [g]; exact originalBook
  exact ⟨w,s,p,stepTest p book l r⟩

end Astra.ExchangeCancel316
