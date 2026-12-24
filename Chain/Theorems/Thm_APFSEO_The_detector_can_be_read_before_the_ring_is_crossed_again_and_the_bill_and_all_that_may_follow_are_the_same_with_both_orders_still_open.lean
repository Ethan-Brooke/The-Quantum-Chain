/-
name: APFSEO_The_detector_can_be_read_before_the_ring_is_crossed_again_and_the_bill_and_all_that_may_follow_are_the_same_with_both_orders_still_open
title: The detector can be read before the ring is crossed again, and the bill and all that may follow are the same, with both orders still open
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can a broken echo decide when the ring turns?" (Closet apf-seo/time-echo-timing-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. marks, detect_before, move_detector: the detector moved to the front.
 2. recorded_first: a record is there and the ring waits, and both orders may follow.
 3. capacity, threshold: four units need a capacity of two.
note: On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheDetectorReadBeforeTheCrossing
import Theorems.Thm_APFSEO_The_far_detector_put_after_either_order_answers_for_the_echo_alone_and_after_its_yes_with_one_record_and_one_grid_both_orders_are_still_told_apart_at_the_same_four_units
import Definitions.Def_APFSEO_TheFarDetectorAfterAnOrderAndTheRoomItLeaves

set_option autoImplicit false

namespace EchoTiming

open PhaseRetention

open Blank362 (branch offered available answer sameFutures forecast_ready)

open APFSib.HeldRingWorld (Hold)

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

open APFSib.Basement (HeldOnD ReEnters)

open WireCheck (Mem G)

open APFPaper6 APFPaper6.TurnRule3 APFOne.Quarter

open APFOne.TubeForm (tubeFormLinks)

open APFSib.Undoing (nudgedTube)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served reached flight)

open Seeker.Link226 (near echo table arrive finish)

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

open Seeker.Prediction312 (respects)

open Blank362 (screen interruption early)

open Seeker.Families090 (cellTestKeys90)

open Seeker.TrialField140 (noFirst liftRun)

open Seeker.Link226 (mk bit)

open Seeker.Trial142 (flightRun)

theorem marks (v : List Lead) (y : Room) (z : StQ gTwo) (same : z.2 = y.2) :
    Executes stepQO (appendW v) z (z.1,(actW y v).2) := by
  induction v generalizing y z with
  | nil =>
    obtain ⟨yg,ym⟩ := y
    obtain ⟨zg,zm⟩ := z
    change zm = ym at same
    subst zm
    rfl
  | cons f v ih =>
    let u : StQ gTwo := (z.1,(runAt (gate f) y).2)
    refine (executes_append stepQO (wireAt (gate f)) (appendW v) _ _).mpr
      ⟨u,?_,ih (runAt (gate f) y) u rfl⟩
    obtain ⟨yg,ym⟩ := y
    obtain ⟨zg,zm⟩ := z
    change zm = ym at same
    subst zm
    exact ⟨_,⟨trivial,rfl⟩,rfl⟩

theorem detect_before (hc : 1 ≤ C) (b : Bool) (k : Fin 2) :
    Executes stepQO (beforeCross k) (launch (table true) b) (mid k) ∧
    (mid k).1.1.1 Seeker.Link226.bit = true ∧
    charge (beforeCross k) = Seeker.Link226.paid ∧
    uptake (bank (mid k).2 1) := by
  let y : StQ gTwo := ((liftRoom (table true) (served k)).1, (actW (served k) early).2)
  have src := ((Seeker.TrialField140.named C hc (respects hc) b k).2 (table true)).1
  have first := marks early (served k) (liftRoom (table true) (served k)) rfl
  have prog : Executes stepQO ((wholeWord k).append (appendW early)) (launch (table true) b) y :=
    (executes_append stepQO _ _ _ _).mpr ⟨_,src,first⟩
  have h : (reached 6 y).1 = (arrive true k).1 :=
    Seeker.Link226.linkedSame (flight 6) (x := y)
      (y := liftRoom (table true) (served k)) rfl (flightRun 6 _) (flightRun 6 _)
  have e : runsQO mk (reached 6 y) := by
    change APFPaper6.TwoWaysGrid.openFirstAt Seeker.Link226.port false (reached 6 y).1.1.2
    rw [h]
    exact (Seeker.Link226.guard true k).mpr rfl
  have keep : ∀ z : StQ gTwo, (actQO mk z).2 = z.2 := fun _ => rfl
  have same : ∀ z v : StQ gTwo, z.1 = v.1 → (actQO mk z).1 = (actQO mk v).1 := by
    rintro ⟨z,_⟩ ⟨v,_⟩ (e : z = v)
    subst e; rfl
  have out : actQO mk (reached 6 y) = mid k := by
    apply Prod.ext
    · exact same (reached 6 y) (arrive true k) h
    · exact (keep (reached 6 y)).trans (Seeker.Trial142.carried 6 y).2.1
  have old := (turnPaid (ServedStudy.named_start C hc b) k)
  refine ⟨(executes_append stepQO _ _ _ _).mpr
    ⟨_,prog,(executes_append stepQO (flight 6) Seeker.Link226.check _ _).mpr
      ⟨_,flightRun 6 y,(Seeker.Link226.readRun _ _).mpr ⟨e,out.symm⟩⟩⟩,?_,?_,
    (interruption old).2.2.2.1⟩
  · have before := run_trial hc b k false
    have hx := before.2.1
    rw [before.2.2.2.1] at hx
    exact hx
  · have spent : charge (wholeWord k) = keys := old.2.2.2.1
    rw [beforeCross,charge_append,charge_append,spent,suffix_empty,Finset.union_empty,
      detector_charge,
      Finset.union_comm,Finset.singleton_union]
    rfl

theorem move_detector (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (o : Bool) :
    Executes stepQO (intervene k o) (launch (table true) b) (record k o) ∧
    charge (intervene k o) = charge (trial k o) ∧
    ∀ {t : Ctx} (v : Word Fr gTwo t),
      InClassQO C gTwo (launch (table true) b) ⟨t,(intervene k o).append v⟩ ↔
      InClassQO C gTwo (launch (table true) b) ⟨t,(trial k o).append v⟩ := by
  have q := detect_before hc b k
  have r := run_trial hc b k o
  have a : Executes stepQO (intervene k o) (launch (table true) b) (record k o) := by
    refine (executes_append stepQO _ _ _ _).mpr ⟨_,q.1,?_⟩
    have eq : record k o = ((mid k).1,(cut k o).2) :=
      Prod.ext r.2.2.2.1 r.2.2.2.2
    rw [eq]
    exact marks (offered o) (actW (served k) early) (mid k) rfl
  have c : charge (intervene k o) = charge (trial k o) := by
    rw [intervene,charge_append,suffix_empty,Finset.union_empty,q.2.2.1,(whole_charge hc b k o).1]
  refine ⟨a,c,?_⟩
  intro t v
  rw [Seeker.Trial142.suffix C _ a v,Seeker.Trial142.suffix C _ r.1 v,c]

theorem capacity (C : NNReal) : cap C gTwo = C + 2 := by
  change C + ((2 : ℕ) : NNReal) = C + 2
  norm_num

theorem recorded_first (hc : 1 ≤ C) (fit : 4 ≤ cap C gTwo) (b : Bool) (k : Fin 2) :
    ¬exactEcho (table true) ∧
    InClassQO C gTwo (launch (table true) b) ⟨gTwo,beforeCross k⟩ ∧
    (mid k).1.1.1 Seeker.Link226.bit = true ∧ uptake (bank (mid k).2 1) ∧
    (∀ o, InClassQO C gTwo (launch (table true) b) ⟨gTwo,intervene k o⟩ ∧
      ∀ ε, bill86 ε ((intervene k o).append screen) = 4*ε) ∧
    ¬ (InClassQO C gTwo (launch (table true) b) ⟨gTwo,(intervene k false).append screen⟩ ↔
       InClassQO C gTwo (launch (table true) b) ⟨gTwo,(intervene k true).append screen⟩) := by
  obtain ⟨u,on,c,up⟩ := detect_before hc b k
  have budget : calibration gTwo (charge (beforeCross k)) ≤ cap C gTwo := by
    rw [c,Seeker.Link226.cost.2.2]; exact fit
  refine ⟨reachable_breaks,⟨⟨_,u⟩,budget⟩,on,up,?_,?_⟩
  · intro o
    obtain ⟨r,d,_⟩ := move_detector hc b k o
    have p := whole_charge hc b k o
    have ok : calibration gTwo (charge (intervene k o)) ≤ cap C gTwo := by
      rw [d,p.1,Seeker.Link226.cost.2.2]; exact fit
    refine ⟨⟨⟨_,r⟩,ok⟩,?_⟩
    intro ε
    have ch : charge ((intervene k o).append screen) = charge ((trial k o).append screen) := by
      rw [charge_append,d,charge_append]
    change ε * calibration gTwo (charge ((intervene k o).append screen)) = _
    rw [ch]
    exact (p.2.2 ε).2
  · rw [(move_detector hc b k false).2.2 screen,(move_detector hc b k true).2.2 screen]
    exact (both_at_four hc fit b k).2.2.2

theorem threshold : cap 1 gTwo = 3 ∧ cap 2 gTwo = 4 := by
  rw [capacity,capacity]; norm_num

end EchoTiming
