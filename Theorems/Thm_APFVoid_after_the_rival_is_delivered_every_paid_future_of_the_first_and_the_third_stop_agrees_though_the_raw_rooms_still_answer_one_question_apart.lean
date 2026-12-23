/-
name: APFVoid_after_the_rival_is_delivered_every_paid_future_of_the_first_and_the_third_stop_agrees_though_the_raw_rooms_still_answer_one_question_apart
title: After the rival is delivered every paid future of the first and the third stop agrees, though the raw rooms still answer one question apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. collapse: after a display of either reading is kept, two preparations with one shown value have one paid future.
 2. register: every count of original services from a room leads to one grid whatever the preparation, and the question across the two rings is still answered there.
 3. original: so on both launches the rival's delivery makes the first and the third stop one, and before it the raw rooms are told apart after any number of services.
note: What the rival loses is lost at its delivery. One step of a proof is written another way, to build under R 176. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_one_fixed_question_across_the_two_rings_runs_only_at_the_third_stop_and_a_four_heading_reading_keeps_its_answer_exactly_with_the_shared_turn
import Theorems.Thm_APFVoid_on_both_original_launches_the_product_and_its_rival_carry_the_whole_task_through_the_three_stops_the_keeper_and_any_number_of_services
import Definitions.Def_APFVoid_AQuestionAcrossTheTwoRingsAndTheWireThatAsksIt

set_option autoImplicit false

namespace Astra.DeliveryFate316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Meet317 (Local)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Repeat098 (end98 repeatWord98)

open Astra.CommonRead316 Astra.DutyTrace316 Astra.DutyRooms316 Astra.DutyReaders316

open Astra.SumKeeper316

open Astra.JointContact316 (contact)

/-- All later typed admissions factor through the displayed value at fixed
    grid and bill. Earlier preparation choices are unavailable to the suffix. -/
theorem collapse {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}
    (p : paid C hr x w s) (q : paid C hr x v t) (b : booked s) (d : booked t)
    (g : s.1 = t.1) (alt : Bool)
    (same : reader alt (array (CommonRead316.signs s)) = reader alt (array (CommonRead316.signs t))) :
    ExchangeMates316.futures C x (finished alt w) (finished alt v) := by
  obtain ⟨l,_,lv⟩ := carried p b alt
  obtain ⟨r,_,rv⟩ := carried q d alt
  have dl : drawn (kept alt s) := by intro k; fin_cases k <;> rfl
  have dr : drawn (kept alt t) := by intro k; fin_cases k <;> rfl
  have eq : ReturnTest.agrees (kept alt s) (kept alt t) := by
    refine ⟨g,fun j => ?_,fun j => ?_⟩
    · exact (dl j).trans (dr j).symm
    · change Fin 18 at j
      exact (lv j).trans ((congrArg (fun z => decide (z = headings ⟨j.val % 4,by omega⟩)) same).trans (rv j).symm)
  intro k u
  exact (l.2.2.2.2.2 u).trans ((and_congr (Seeker.Return297.moves u eq).2 Iff.rfl).trans (r.2.2.2.2.2 u).symm)

/-- All registered service return grids, even taken as an entire history
    indexed by repetition count, are shared. The contact is still readable
    in the actual returned room at each of those same cuts. -/
theorem register {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (hc : 1 ≤ C) (p : paid C hr x w s) (g : Renewal319.namedGrid s) (n : ℕ)
    (reference : Seeker.Contact.Memory) :
    ∃ z : Room, Executes step (repeatWord98 n) s z ∧
      Seeker.Persistence307.paid C hr x (w.append (repeatWord98 n)) z ∧
      z.1 = (end98 (n+1) reference).1 ∧
      (InClass C gTwo x ⟨gTwo,(w.append (repeatWord98 n)).append JointContact316.test⟩ ↔
        contact (CommonRead316.signs s) = true) := by
  obtain ⟨z,run,paidZ,ag,_⟩ := Renewal319.renew hc p g n
  exact ⟨z,run,paidZ,ag.1.trans (Renewal319.commonGrid _ _ _),(JointContact316.originalService hc p g n).2⟩

/-- Entry versus A then B on one prepared word. After the rival's delivery
    every possible common paid continuation agrees between the two. -/
theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := Seeker.Source241.initial (Launch316.realInput side)
    ∃ (w : Local) (s : Room),
      ExchangeMates316.futures C x (finished true (word w 0)) (finished true (word w 2)) ∧
      ∀ j : Fin 3, ∀ n : ℕ, ∃ z : Room,
        Executes step (repeatWord98 n) (room s j) z ∧
        Seeker.Persistence307.paid C hr x ((word w j).append (repeatWord98 n)) z ∧
        z.1 = (end98 (n+1) s.2).1 ∧
        (InClass C gTwo x ⟨gTwo,((word w j).append (repeatWord98 n)).append JointContact316.test⟩ ↔ j=2) := by
  intro x
  obtain ⟨w,s,cuts⟩ := DutyRooms316.cuts C hc hr side
  obtain ⟨p,b,g,a,_⟩ := cuts 0
  obtain ⟨q,d,f,c,_⟩ := cuts 2
  refine ⟨w,s,collapse p q b d (g.trans f.symm) true ?_,?_⟩
  · rw [a,c]; decide
  · intro j n
    obtain ⟨u,_,grid,signs,_⟩ := cuts j
    obtain ⟨z,go,paidZ,field,read⟩ := register hc u grid n s.2
    rw [signs,JointContact316.truth.2.2,decide_eq_true_eq] at read
    exact ⟨z,go,paidZ,field,read⟩

end Astra.DeliveryFate316
