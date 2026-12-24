/-
name: APFSEO_With_any_table_of_links_laid_on_the_two_orders_of_the_second_ring_run_after_the_service_at_the_same_whole_bill_and_gate_three_still_tells_them_apart
title: With any table of links laid on, the two orders of the second ring run after the service at the same whole bill, and gate three still tells them apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Can a broken echo decide when the ring turns?" (Closet apf-seo/time-echo-timing-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. both, fixed, skips: two paid cuts on the same grid.
 2. linked: every later word, with its whole bill.
 3. screen_run, linked_answer: the question at gate three.
note: On the original serving trial with a supplied table of links. It asks for no change of count, and P10 stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSEO_TheTwoOrdersAfterAnEarlyCutAndTheRoomWithLinksLaidOnIt
import Theorems.Thm_APFSEO_A_return_that_one_hold_gives_with_a_fixed_ring_for_reference_changes_nothing_or_is_half_a_turn_and_the_third_mark_re_enters_exactly_in_the_second_case
import Definitions.Def_APFSEO_AReturnThatOneHoldGivesForEverySettledStart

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

theorem both (hc : 1 ≤ C) (b : Bool) (k : Fin 2) :
    (∀ o, paid C (respects hc) (start site b named83) (order k o) (cut k o)) ∧
    ¬ (answer C (start site b named83) (order k false) ↔
       answer C (start site b named83) (order k true)) := by
  have p := turnPaid (ServedStudy.named_start C hc b) k
  obtain ⟨_,_,_,_,h,e,_⟩ := interruption p
  exact ⟨h,e⟩

theorem fixed (k : Fin 2) (o : Bool) : (cut k o).1 = (served k).1 := by
  rw [cut,Blank362.grid,Blank362.grid]

theorem skips (k : Fin 2) (o : Bool) : noFirst (order k o) = true := by
  have x {g h i : Ctx} (v : Word Fr g h) (u : Word Fr h i)
      (hv : noFirst v = true) (hu : noFirst u = true) : noFirst (v.append u) = true := by
    induction v with
    | nil => exact hu
    | cons f w ih =>
      obtain ⟨hf,hw⟩ := Bool.and_eq_true_iff.mp hv
      exact Bool.and_eq_true_iff.mpr ⟨hf,ih u hw hu⟩
  exact x _ (appendW (offered o)) (x _ (appendW early) (Seeker.TrialField140.wholeSkips k) rfl) (by cases o <;> rfl)

theorem linked (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (o : Bool) (L : LinksQ) :
    Executes stepQO (order k o) (launch L b) (liftRoom L (cut k o)) ∧
    InClassQO C gTwo (launch L b) ⟨gTwo,order k o⟩ ∧
    charge (order k o) = keys ∧
    (∀ ε, bill86 ε (order k o) = 3*ε) ∧
    Seeker.Return.satisfies C (respects hc) (cut k o) ∧
    ∀ {t : Ctx} (v : Word Fr gTwo t),
      InClassQO C gTwo (launch L b) ⟨t,(order k o).append v⟩ ↔
        (∃ z, Executes stepQO v (liftRoom L (cut k o)) z) ∧
        calibration gTwo (keys ∪ charge v) ≤ cap C gTwo := by
  have p := (both hc b k).1 o
  have e := liftRun _ (skips k o) L p.1
  refine ⟨e,⟨⟨_,e⟩,p.2.1.2⟩,p.2.2.2.1,p.2.2.2.2.1,p.2.2.1.1,?_⟩
  intro t v
  unfold launch
  rw [Seeker.Trial142.suffix C _ e v,p.2.2.2.1]

theorem screen_run (y : StQ gTwo) :
    (∃ z, Executes stepQO screen y z) ↔ (bank y.2 1).2 3 = true := by
  constructor
  · rintro ⟨_,_,⟨_,rfl⟩,_,⟨h,_⟩,_⟩
    exact h
  · intro h
    exact ⟨_,_,⟨trivial,rfl⟩,_,⟨h,rfl⟩,rfl⟩

theorem linked_answer (hc : 1 ≤ C) (b : Bool) (k : Fin 2) (o : Bool) (L : LinksQ) :
    InClassQO C gTwo (launch L b) ⟨gTwo,(order k o).append screen⟩ ↔
      answer C (start site b named83) (order k o) := by
  have p := (both hc b k).1 o
  have q := (linked hc b k o L).2.2.2.2.2 screen
  have cost : calibration gTwo (charge (order k o)) ≤ cap C gTwo := p.2.1.2
  rw [p.2.2.2.1] at cost
  rw [q,screen_run,Finset.union_eq_left.mpr (show charge screen ⊆ keys from cellTestKeys90 13),
    and_iff_left cost,(Blank362.reading p).1]
  rfl

end EchoTiming
