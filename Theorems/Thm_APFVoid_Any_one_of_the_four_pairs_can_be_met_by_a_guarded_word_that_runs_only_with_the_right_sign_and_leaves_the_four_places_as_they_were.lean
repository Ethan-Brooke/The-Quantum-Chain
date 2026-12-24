/-
name: APFVoid_Any_one_of_the_four_pairs_can_be_met_by_a_guarded_word_that_runs_only_with_the_right_sign_and_leaves_the_four_places_as_they_were
title: Any one of the four pairs can be met by a guarded word that runs only with the right sign and leaves the four places as they were
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 042, durability, cancellation and how often the members meet on 096 (Closet void/durability-096), 23 December 2026, 15:46. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 move, spent, fly, stepAt, holds: and so any finite list of pairs, in the order given.
note: The list is supplied. P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_AGuardedMeetingOfOneChosenPairAndARowOfThem
import Theorems.Thm_APFVoid_Just_before_the_stop_every_yes_or_no_of_the_four_places_can_still_be_asked_and_the_word_that_stops_and_clears_is_refused_before_the_exchange_and_runs_after_it
import Theorems.Thm_APFVoid_For_runs_that_visit_the_same_pairs_whatever_the_phases_four_settings_with_answers_four_nought_nought_nought_hold_exactly_when_each_pair_was_met_once
import Definitions.Def_APFVoid_AQuestionOfTheFourPlacesAskedAtTheEnd
import Definitions.Def_APFVoid_AListOfVisitsToTheFourPairsAndTheFourSettings

set_option autoImplicit false

noncomputable section

namespace Astra.Selected096

open APFPaper1.Continuation APFOne

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (move91)

open EmissionMultiplicity (W source kept)

open JointReading096 (Family finalRoom)

open JointFlight096 (Slot laps)

open NativeGuard096 (Data data ask output law fee writes)

open Line096 (Line arm waitFor obs time)

open LineWire096 (unpack tab)

open ContactRun096 (shift)

open Crossings096 (payload)

theorem move (s z : Room) (i : FourChecks096.Site) (b : Option Bool) :
    Executes step (tryOne i b) s z ↔ arm (contact i (tab s))=b ∧ z=result s i b := by
  have f := (HeldPortFlight.flight (waitFor b) (output (guard i b) id s)).1
  have k := (UnitTests096.fly 4 (move91^[waitFor b] (output (guard i b) id s))).1
  constructor
  · intro h
    obtain ⟨_,u,v⟩ := (executes_append step _ _ _ _).mp h
    obtain ⟨_,x,y⟩ := (executes_append step _ _ _ _).mp u
    obtain ⟨yes,rfl⟩ := (law _ _ _ _).mp x
    rw [(Seeker.Pair083.reached83 _ y).symm.trans (Seeker.Pair083.reached83 _ f)] at v
    exact ⟨beq_iff_eq.mp yes,(Seeker.Pair083.reached83 _ v).symm.trans (Seeker.Pair083.reached83 _ k)⟩
  · rintro ⟨h,rfl⟩
    exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,(law _ _ _ _).mpr ⟨beq_iff_eq.mpr h,rfl⟩,f⟩,k⟩

theorem spent (i : FourChecks096.Site) (b : Option Bool) : charge (tryOne i b) ⊆ keys := by
  rw [tryOne,charge_append,charge_append,(HeldPortFlight.flight _ kept).2,
    (UnitTests096.fly _ kept).2,Finset.union_empty,Finset.union_empty]
  exact fee _ _

theorem fly (n : ℕ) (s z : Room) (h : s.1=z.1) :
    (shift n s).1=(shift n z).1 ∧ (shift n s).2=s.2 := by
  have a : (move91^[n] s).1=(move91^[n] z).1 ∧ (move91^[n] s).2=s.2 := by
    induction n with
    | zero => exact ⟨h,rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact ⟨congrArg (fun v => (v.1,Seeker.Lineage091.lap91 v.2)) ih.1,ih.2⟩
  have p (m : ℕ) (x y : Room) (same : x.1=y.1) :
      ((TwoRouteCounts096.advance true)^[m] x).1=((TwoRouteCounts096.advance true)^[m] y).1 := by
    induction m with
    | zero => exact same
    | succ m ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact congrArg (fun v => (v.1,RouteRim096.firstLap v.2)) ih
  exact ⟨p 4 _ _ a.1,a.2⟩

theorem stepAt {s : Room} {t : Line} {l : List Slot} (h : Cut s t l) (i : FourChecks096.Site) :
    let b := arm (contact i t)
    Cut (result s i b) t (contact i t::l) := by
  intro b
  have g : guard i b (data s)=true := beq_iff_eq.mpr (by change arm (contact i (tab s))=b; rw [h.2.2])
  have k := writes (guard i b) id s
  have f := fly (waitFor b) _ _ (k.2.trans h.1)
  have m : Written096.markedHere (output (guard i b) id s) := by
    intro j
    exact (NativeGuard096.reads (guard i b) s).trans g
  refine ⟨?_,?_,?_⟩
  · have p : waitFor b=laps (contact i t) := time _
    rw [ContactRun096.newField,result,f.1,p]
  · unfold Written096.markedHere result
    rw [f.2]; exact m
  · unfold tab data result
    rw [f.2]
    exact (congrArg unpack k.1).trans h.2.2

theorem holds {s : Room} {t : Line} (h : Cut s t []) (is : FourChecks096.Trace) :
    Executes step (tape t is) s (after s t is) ∧ charge (tape t is) ⊆ keys ∧
    Cut (after s t is) t (is.map (fun i => contact i t)) := by
  induction is with
  | nil => exact ⟨rfl,Finset.empty_subset _,h⟩
  | cons i is ih =>
    refine ⟨(executes_append step _ _ _ _).mpr ⟨_,ih.1,
      (move _ _ _ _).mpr ⟨by rw [ih.2.2.2.2],rfl⟩⟩,?_,stepAt ih.2.2 _⟩
    rw [tape,charge_append]
    exact Finset.union_subset ih.2.1 (spent _ _)

end Astra.Selected096
