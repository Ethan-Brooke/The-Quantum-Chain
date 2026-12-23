/-
name: APFSeeker_On_the_paid_service_the_question_at_gate_three_after_each_of_the_two_orders_at_the_whole_bill_of_three_tells_whether_the_crossing_was_safe
title: On the paid service the question at gate three after each of the two orders, at the whole bill of three, tells whether the crossing was safe
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 362 (Closet seeker/362), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. reading, available, paid_test: both orders from one cut, and the question after each.
 2. successful: a yes is run and leaves the service paid.
 3. blank_separates: at the crossing that is too early the answers differ.
note: On the original serving trial. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheQuestionAtGateThreeOfTheSecondRingAndTheTwoOrdersAsWires
import Theorems.Thm_APFSeeker_On_both_original_launches_the_paid_service_runs_a_ring_into_the_blank_state_and_out_by_either_list_and_the_two_ends_are_paid_at_one_bill_and_half_a_turn_apart
import Theorems.Thm_APFSeeker_On_a_reached_history_a_crossing_is_safe_exactly_when_it_wakes_the_ring_and_two_fixed_mirror_orders_of_seven_refreshes_end_with_the_same_third_mark
import Definitions.Def_APFSeeker_TheWiresIntoTheBlankRingAndTheTwoWaysOutAsPaidEnds
import Definitions.Def_APFSeeker_SevenRefreshesAndTheirMirrorAndWhatTheThirdMarkReadsAfterEach

set_option autoImplicit false

namespace Blank362

open CausalOrder

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf knockSecondWire)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Domain089 (context89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Pair083 (named83)

open Seeker.Price086 (bill86)

open Seeker.Knock132 Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Meet317

open APFBuilder.OccupantRebuilt (ringsOf ofMarks)

open RawRotation (PairState)

open WireCheck (tracks raw raw_out)

open ReentryStudy OwnMotion ServedStudy CompletionStudy

open APFSib.E4AsWritten (TurnsSome)

open APFPaper5.K1.SideAndRing (knock St)

open APFOne.TheFamilyOnTheRing (a_held_ring_knocked_is_held_and_its_two_outputs_turn_a_quarter)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Families090 (cellTest90 cellTestKeys90 cellTestRuns90)

theorem reading (p : paid C hr x w s) :
    (answer C x w ↔ (bank s.2 1).2 3 = true) ∧
    charge (w.append screen) = keys ∧ ∀ ε, bill86 ε (w.append screen) = 3*ε := by
  have cert : charge screen ⊆ keys := cellTestKeys90 13
  have combined := Finset.union_eq_left.mpr cert
  have price : charge w = keys := p.2.2.2.1
  have cap0 : calibration gTwo (charge w) ≤ APFOne.cap C gTwo := p.2.1.2
  rw [price] at cap0
  have total : charge (w.append screen) = keys := by rw [charge_append,price,combined]
  have small : calibration gTwo (charge screen) ≤ APFOne.cap C gTwo :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card cert)) cap0
  have enough : calibration gTwo (keys ∪ charge screen) ≤ APFOne.cap C gTwo := by
    rw [combined]; exact cap0
  have tail := p.2.2.2.2.2 screen
  have room := cellTestRuns90 C s 13
  exact ⟨tail.trans ((and_congr_right (fun _ => iff_of_true enough small)).trans room),
    total,Seeker.Service097.priced97 _ total⟩

/-- From the identical actual paid cut before the next feedback, take that
    feedback and either of two schedules of seven subset evaluations. -/
theorem available (p : Active C hr x w s) (h0 : held (bank s.2 0))
    {z : St} (h : Follow true (bank s.2 1) z) (b : Bool) :
    let t := actW s (offered b)
    let y := CompletionStudy.flip (bank s.2 1)
    Executes step (appendW (offered b)) s t ∧ charge (appendW (offered b)) = ∅ ∧
    paid C hr x (branch w b) t ∧
    bank t.2 0 = bank s.2 0 ∧ bank t.2 1 = checkEnd b y ∧
    (answer C x (branch w b) ↔ read3 b y = true) ∧
    charge ((branch w b).append screen) = keys ∧
    ∀ ε, bill86 ε ((branch w b).append screen) = 3*ε := by
  intro t y
  obtain ⟨e,g⟩ := all_prefixes p (offered b)
  obtain ⟨r,k⟩ := realize (one_active p (wire 1 true)) (schedule b)
  have v := bank_step s p.2 1 1 true
  rw [if_pos rfl] at v
  rw [v] at k
  have a := bank_step s p.2 1 0 true
  rw [if_neg (by decide)] at a
  have left : bank t.2 0 = bank s.2 0 := r.trans a
  have right : bank t.2 1 = checkEnd b y := k
  have rest : paid C hr x (branch w b) t := by
    apply (paid_iff g).mpr
    change held (bank t.2 0) ∧ held (bank t.2 1)
    rw [left,right]
    have v0 := (checks_on_reached h).1
    exact ⟨h0,by cases b; exact v0.1; exact v0.2⟩
  have bill := reading rest
  rw [right] at bill
  exact ⟨e,suffix_empty _,rest,left,right,bill⟩

theorem paid_test (p : Active C hr x w s) (h0 : held (bank s.2 0))
    {z : St} (h : Follow true (bank s.2 1) z) :
    let y := CompletionStudy.flip (bank s.2 1)
    Settles y ↔ ¬held y ∧ (answer C x (branch w false) ↔ answer C x (branch w true)) := by
  have a := (available p h0 h false).2.2.2.2.2.1
  have b := (available p h0 h true).2.2.2.2.2.1
  dsimp only
  refine (test_iff h).trans ?_
  rw [a,b]
  exact and_congr_right fun _ => by
    generalize read3 false _ = u
    generalize read3 true _ = v
    cases u <;> cases v <;> decide

/-- A positive answer is executed and remains a settled full-task cut. -/
theorem successful (p : paid C hr x w s) (h : answer C x w) :
    ∃ t, Executes step screen s t ∧ paid C hr x (w.append screen) t ∧
      t.1 = s.1 ∧ t.2.2 = s.2.2 := by
  let f : Lead := APFMark.Words.bringIn twoModulators 13
  let t := runAt f s
  have a : ∀ i, value (t.2.1 i) = true := by
    intro i
    fin_cases i <;> exact (reading p).1.mp h
  have live0 := (applyWire (weaken p) f a).2.2.1
  have run : Executes step screen s t := ⟨t,⟨trivial,rfl⟩,t,⟨a 0,rfl⟩,rfl⟩
  have unchanged : t.2.2 = s.2.2 := by
    funext i
    fin_cases i <;> rfl
  have live1 : live C hr t := by
    refine ⟨live0,a,?_⟩
    intro i
    have eq : context89 t.2 i = context89 s.2 i := by
      fin_cases i <;> apply Prod.ext <;> first | rfl | (funext j; fin_cases j <;> rfl)
    rw [eq]
    exact p.2.2.1.2.2 i
  exact ⟨t,run,appendPaid p screen run live1 (cellTestKeys90 13),rfl,unchanged⟩

theorem blank_separates (p : paid C hr x w s) (n : ℕ) :
    let v := w.append (appendW (stem n))
    let firstAnswer := answer C x (v.append (appendW (lastThree false)))
    let otherAnswer := answer C x (v.append (appendW (lastThree true)))
    firstAnswer ↔ ¬otherAnswer := by
  obtain ⟨_,_,_,_,e,_⟩ := fork p n
  have a := (reading (e false).2.2.1).1
  have b := (reading (e true).2.2.1).1
  rw [(e false).2.2.2.2.2] at a
  rw [(e true).2.2.2.2.2] at b
  dsimp only
  rw [a,b]
  cases (bank s.2 1).1 <;> decide

end Blank362
