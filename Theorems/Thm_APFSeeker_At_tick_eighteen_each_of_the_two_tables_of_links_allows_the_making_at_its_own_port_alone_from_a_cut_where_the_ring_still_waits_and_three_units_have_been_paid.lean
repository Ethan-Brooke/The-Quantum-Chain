/-
name: APFSeeker_At_tick_eighteen_each_of_the_two_tables_of_links_allows_the_making_at_its_own_port_alone_from_a_cut_where_the_ring_still_waits_and_three_units_have_been_paid
title: At tick eighteen each of the two tables of links allows the making at its own port alone, from a cut where the ring still waits and three units have been paid
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 364 (Closet seeker/364), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. reached_cut: the common cut, with the task kept.
 2. book_empty, fresh, choice, ready, price: a new address, the choice, and four units in all.
note: On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheCommonCutAtTickEighteenAndAMakingAtEitherPort
import Theorems.Thm_APFSEO_The_detector_can_be_read_before_the_ring_is_crossed_again_and_the_bill_and_all_that_may_follow_are_the_same_with_both_orders_still_open
import Theorems.Thm_APFSeeker_On_the_two_nominated_tables_of_links_the_field_at_tick_eighteen_is_one_of_two_bright_pairs_at_one_of_two_ports_and_nothing_at_the_other
import Definitions.Def_APFSEO_TheDetectorReadBeforeTheCrossing
import Definitions.Def_APFSeeker_TwoPortsAtTickEighteenAndWhatIsBrightThere

set_option autoImplicit false

namespace Ports364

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

open Seeker.Trial142 (flightRun flightCharge carried)

open EchoTiming (launch cut)

private theorem arriving (a : Bool) (k : Fin 2) :
    Executes stepQO (flight 18) (prior a k) (atGate a k) := by
  have g : (reached 18 (prior a k)).1 = (reached 18 (liftRoom (table a) (served k))).1 :=
    Seeker.Link226.linkedSame (flight 18) (x := prior a k)
      (y := liftRoom (table a) (served k)) rfl (flightRun 18 _) (flightRun 18 _)
  have h : reached 18 (prior a k) = atGate a k :=
    Prod.ext (g.trans (Prod.ext (Prod.ext (carried 18 (liftRoom (table a) (served k))).1
      (Seeker.Trial142.physicalField 18 (table a) k)) rfl)) (carried 18 (prior a k)).2.1
  exact (congrArg (Executes stepQO (flight 18) (prior a k)) h).mp (flightRun 18 _)

theorem reached_cut (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (a : Bool) :
    Seeker.HeldGrid138.OriginalRun C (respects hc) b k ∧
    InClassQO C gTwo (launch (table a) b) ⟨gTwo,wholeWord k⟩ ∧
    Executes stepQO (stem k) (launch (table a) b) (atGate a k) ∧
    charge (stem k) = keys ∧ InClassQO C gTwo (launch (table a) b) ⟨gTwo,stem k⟩ ∧
    (∀ ε, bill86 ε (stem k) = 3*ε) ∧
    (atGate a k).2 = (actW (served k) early).2 ∧
    uptake (bank (atGate a k).2 1) ∧
    Seeker.Return.satisfies C (respects hc) ((atGate a k).1.1,(atGate a k).2) := by
  obtain ⟨orig,sys⟩ := Seeker.TrialField140.named C hc (respects hc) b k
  obtain ⟨run,adm,_⟩ := sys (table a)
  have p := turnPaid (ServedStudy.named_start C hc b) k
  have e := interruption p
  have u : Executes stepQO (stem k) (launch (table a) b) (atGate a k) := by
    refine (executes_append stepQO _ _ _ _).mpr ⟨prior a k,?_,arriving a k⟩
    exact (executes_append stepQO _ _ _ _).mpr
      ⟨_,run,EchoTiming.marks early (served k) (liftRoom (table a) (served k)) rfl⟩
  have old : charge (wholeWord k) = keys := p.2.2.2.1
  have cost : charge (stem k) = keys := by
    have e0 := charge_append ((wholeWord k).append (appendW early)) (flight 18)
    rw [charge_append (wholeWord k) (appendW early),old,flightCharge,suffix_empty,Finset.union_empty,Finset.union_empty] at e0
    exact e0
  have inside : calibration gTwo (charge (stem k)) ≤ cap C gTwo := by
    rw [cost,← old]
    exact adm.2
  have m : (atGate a k).2 = (actW (served k) early).2 := rfl
  refine ⟨orig,adm,u,cost,⟨⟨_,u⟩,inside⟩,Seeker.Service097.priced97 _ cost,m,?_,?_⟩
  · rw [m]
    exact e.2.2.2.1
  · have task : Seeker.Return.satisfies C (respects hc) (actW (served k) early) :=
      e.1.1.2.2.1
    refine Seeker.Link226.task C (respects hc) _ ((atGate a k).1.1,(atGate a k).2) task ?_ m
    have h : (atGate a k).1.1.1 = (served k).1.1 := rfl
    exact congrFun (h.trans (congrArg Prod.fst (Blank362.grid (served k) early)).symm) _

theorem book_empty (k : Fin 2) (d : Bool) : (served k).1.1 (slot d) = false := rfl

theorem fresh (a : Bool) (k : Fin 2) (d : Bool) :
    (atGate a k).1.1.1 (slot d) = false := by
  have h : (atGate a k).1.1.1 = (served k).1.1 := rfl
  exact (congrFun h (slot d)).trans (book_empty k d)

theorem choice (a : Bool) (k : Fin 2) (d : Bool) :
    runsQO (make d) (atGate a k) ↔ d = a := by
  change TwoWaysGrid.openFirstAt (port d) true (Seeker.Native142.state 18 (table a)) ↔ _
  refine (Seeker.Native142.openIff (table a) 18 (port d) true).trans ?_
  rw [pattern]
  cases d <;> cases a <;> simp [TwoWays.firstOpen,bright,TwoWaysGrid.zeroJ,Num4.mk.injEq]

theorem ready (z : StQ gTwo) (d : Bool) (y : StQ gTwo) :
    Executes stepQO (collect d) z y ↔ runsQO (make d) z ∧ y = actQO (make d) z := by
  constructor
  · rintro ⟨_,⟨h,rfl⟩,_,⟨_,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    have on : runsQO (read d) (actQO (make d) z) := by
      change Function.update z.1.1.1 (slot d) true (slot d) = true
      exact Function.update_self ..
    exact ⟨_,⟨h,rfl⟩,_,⟨on,rfl⟩,rfl⟩

theorem price (d : Bool) : charge (collect d) = {key d} ∧ key d ∉ keys ∧
    calibration gTwo (spent d) = 4 := by
  have freshKey : key d ∉ keys := by
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    simp [key,slot,inlE,inrE,TiedGrid.wayRec,TiedGrid.pairRec]
  refine ⟨?_,freshKey,?_⟩
  · simp [collect,charge,make,read,Word.single,keptByFragments,keptFrag,TiedGrid.kf,key,slot,inlE]
  · have old := ServingMotion.exact_bill site
    change (keys.card : NNReal) = 3 at old
    change (((insert (key d) keys).card : Nat) : NNReal) = 4
    rw [Finset.card_insert_of_notMem freshKey,Nat.cast_add,old]
    norm_num

end Ports364
