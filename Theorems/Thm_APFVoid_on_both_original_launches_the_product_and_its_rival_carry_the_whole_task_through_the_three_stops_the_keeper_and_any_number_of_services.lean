/-
name: APFVoid_on_both_original_launches_the_product_and_its_rival_carry_the_whole_task_through_the_three_stops_the_keeper_and_any_number_of_services
title: On both original launches the product and its rival carry the whole task through the three stops, the keeper and any number of services
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. renewDisplay: after the keeper, any number of the original services keep the shown value on all eighteen inner cells, paid at the original price.
 2. original: on one prepared word, at each stop, both readers are paid and keep the task; the raw question runs as it should; the two agree before the third stop; and one question tells them apart there.
note: So the original service does not choose between them. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_with_four_headings_and_the_first_two_stops_given_keeping_one_raw_answer_through_the_three_stops_is_the_shared_turn
import Definitions.Def_APFVoid_TheRawAnswerOfOneCellAtTheThreeStops

set_option autoImplicit false

namespace Astra.RegisteredTrace316

open APFOne APFPaper1.Continuation LawsOfForm

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Meet317 (Local)

open Seeker.Repeat098 (repeatWord98 end98)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Astra.CommonRead316 Astra.DutyTrace316 Astra.DutyRooms316 Astra.DutyReaders316 Astra.DutyDecision316

open Astra.SumKeeper316 Astra.Launch316

/-- Rerun the original registered service on either displayed result, from its
    literal kept endpoint. The field may evolve on renewal. The reported phase
    survives at every one of the eighteen output positions. -/
theorem renewDisplay {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (hc : 1 ≤ C) (p : paid C hr x w s) (g : Renewal319.namedGrid s) (alt : Bool) (n : ℕ) :
    ∃ z : Room, Executes step (repeatWord98 n) (kept alt s) z ∧
      Seeker.Persistence307.paid C hr x ((finished alt w).append (repeatWord98 n)) z ∧
      ∀ j : Fin 18, answers z j = answers (kept alt s) j := by
  have book : booked s := by unfold booked; rw [g]; exact originalBook
  have start := (carried p book alt).1
  have grid : Renewal319.namedGrid (out alt s) := g
  have base : kept alt s = end98 0 (out alt s).2 :=
    ((ServingMotion.executes_iff _ _ _).mp (Renewal319.keeperAt grid)).2.symm
  let m := (out alt s).2
  have run : Executes step (repeatWord98 n) (end98 0 m) (end98 (n+1) m) := by
    induction n with
    | zero => exact (Seeker.Repeat098.nextService98 C hc hr 0 m).1
    | succ n ih =>
      exact (executes_append step _ _ _ _).mpr ⟨_, ih, (Seeker.Repeat098.nextService98 C hc hr (n+1) m).1⟩
  have met := (Seeker.Repeat098.nextService98 C hc hr n m).2.2
  have actual : Executes step (repeatWord98 n) (kept alt s) (end98 (n+1) m) := by
    rw [base]
    exact run
  have full := (executes_append step _ _ _ _).mpr ⟨_, start.1,actual⟩
  have cost : charge ((finished alt w).append (repeatWord98 n)) = keys := by
    rw [charge_append,start.2.2.2.1,Seeker.Repeat098.resource98,Finset.union_self]
  refine ⟨_,actual,⟨full,⟨⟨_,full⟩,?_⟩,met,cost,Seeker.Service097.priced97 _ cost,?_⟩,?_⟩
  · change calibration gTwo (charge _) ≤ cap C gTwo
    rw [cost,← start.2.2.2.1]
    exact start.2.1.2
  · intro t u
    rw [Seeker.Close124.fitsAfter C _ full,cost]; rfl
  · intro j
    rw [base]
    exact congrArg value ((Seeker.Repeat098.offList98 _ m j).trans (Seeker.Repeat098.offList98 0 m j).symm)

/-- Both original launches and a single common prepared word per launch.
    Every branch below includes the original whole-task and spent-prefix
    guards through 'paid'. All probes use their literal unchanged words. -/
theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := Seeker.Source241.initial (realInput side)
    ∃ (w : Local) (s : Room), ∀ j : Fin 3,
      let v := word w j
      let t := room s j
      paid C hr x v t ∧ profile C hr t = profile C hr s ∧
      (InClass C gTwo x ⟨gTwo,v.append (Astra.RawCrossed316.query 13)⟩ ↔ seen13 j = true) ∧
      (j ≠ 2 → ExchangeMates316.futures C x (finished false v) (finished true v)) ∧
      ∀ alt : Bool, Seeker.Persistence307.paid C hr x (finished alt v) (kept alt t) ∧
        profile C hr (kept alt t) = profile C hr s ∧
        (InClass C gTwo x ⟨gTwo,(finished alt v).append (Astra.RawCrossed316.query 2)⟩ ↔
          j = 2 ∧ alt = false) ∧
        ∀ n : ℕ, ∃ z : Room, Executes step (repeatWord98 n) (kept alt t) z ∧
          Seeker.Persistence307.paid C hr x ((finished alt v).append (repeatWord98 n)) z ∧
          ∀ k : Fin 18, answers z k = answers (kept alt t) k := by
  intro x
  obtain ⟨w,s,cuts⟩ := DutyRooms316.cuts C hc hr side
  refine ⟨w,s,fun j => ?_⟩
  obtain ⟨p,b,g,sig,same⟩ := cuts j
  refine ⟨p,same,(raw13 p j sig).1,fun h => sameBeforeAB p b j h sig,fun alt => ?_⟩
  obtain ⟨q,eq,_⟩ := carried p b alt
  exact ⟨q,eq.trans same,(lastProbe p b j sig alt).1,renewDisplay hc p g alt⟩

end Astra.RegisteredTrace316
