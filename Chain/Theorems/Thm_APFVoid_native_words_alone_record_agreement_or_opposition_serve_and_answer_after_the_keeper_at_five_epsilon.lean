/-
name: APFVoid_native_words_alone_record_agreement_or_opposition_serve_and_answer_after_the_keeper_at_five_epsilon
title: Native words alone record agreement or opposition, serve, and answer after the keeper, at five epsilon
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Of two offered native words just the one that matches the field runs. Each then reaches the original writer and keeper.
 2. The record is still in the grid's own book, and the read of opposition runs just on the opposed history.
 3. That whole offer keeps five addresses on either history. At five, just the matching words are allowed.
note: From the two supplied signed fields; the supply is not native. The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoNativeWordsThatMarkASignServeAndReadItAgain
import Theorems.Thm_APFVoid_flown_six_ticks_the_two_signed_fields_light_two_different_places_and_each_leaves_the_others_place_dark
import Definitions.Def_APFVoid_TheTwoSuppliedFieldsThePlacesTheyLightAndTheSteeredField

set_option autoImplicit false

namespace Astra.NativeKeeper093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open Seeker.Orbit101 (laps101 room101 lapRun101 lapCharge101)

open PortDelivery093 (finish)

open NativeFringe093

theorem opens (d t : Bool) (m : Memory) :
    KeptSign093.possible (acquire t) (root d m) ↔ d=t := by
  constructor
  · rintro ⟨z,go⟩
    obtain ⟨cut,pre,v,⟨guard,_⟩,_⟩ := (executes_append step _ _ _ _).mp go
    have eq := (Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ (lapRun101 2 (root d m)))
    subst cut; exact (firstGate d t).mp guard
  · rintro rfl
    exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,lapRun101 2 (root d m),_,
      ⟨(firstGate d d).mpr rfl,rfl⟩,rfl⟩⟩

theorem tagRun (d : Bool) (m : Memory) : Executes step (acquire d) (root d m) (tagged d m) :=
  (executes_append step _ _ _ _).mpr ⟨_,lapRun101 2 _,_,⟨(firstGate d d).mpr rfl,rfl⟩,rfl⟩

theorem preRun (d : Bool) (m : Memory) : Executes step (prep d) (root d m) (ready d m) := by
  apply (executes_append step _ _ _ _).mpr
  refine ⟨_,tagRun d m,?_⟩
  cases d with
  | false => exact lapRun101 2 _
  | true =>
    have guard : runs (make bend false) (room101 1 (tagged true m)) := by
      change TwoWaysGrid.openSecondAt bend false (PortFlight093.flight 1
        (TwoWaysGrid.madeSecondF _ true (PortFlight093.flight 2 (input true))))
      rw [acquired]; exact steering.1
    exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
      ⟨_,lapRun101 1 _,_,⟨guard,rfl⟩,rfl⟩,lapRun101 1 _⟩

theorem response (d : Bool) (m : Memory) : PortFlight093.writerAt 2 (ready d m).1.2 =
    if d then (⟨0,0,0,-16⟩,⟨0,-8,0,0⟩) else (⟨0,0,0,48⟩,⟨0,48,0,0⟩) := by
  cases d with
  | false =>
    change PortFlight093.writerAt 2 (PortFlight093.flight 2 (TwoWaysGrid.madeSecondF _ true
      (PortFlight093.flight 2 (input false)))) = _
    rw [acquired]; exact writes.1
  | true =>
    change PortFlight093.writerAt 2 (PortFlight093.flight 1 (TwoWaysGrid.madeSecondF bend false
      (PortFlight093.flight 1 (TwoWaysGrid.madeSecondF _ true (PortFlight093.flight 2 (input true)))))) = _
    rw [acquired,steering.2]; exact writes.2

theorem serves (d : Bool) (m : Memory) (C : NNReal) (hr : Respects C) :
    Executes step (history d) (root d m) (finish (ready d m)) ∧
    Seeker.Return.satisfies C hr (finish (ready d m)) := by
  have nz : PortFlight093.writerAt 2 (ready d m).1.2 ≠ TwoWaysGrid.zeroJ := by
    rw [response]; cases d <;> decide +kernel
  have sv := PortDelivery093.service C hr _ nz
  exact ⟨(executes_append step _ _ _ _).mpr ⟨_,preRun d m,sv.1⟩,sv.2⟩

theorem recorded (d t : Bool) (m : Memory) :
    (finish (ready d m)).1.1 (key (contact t) true) = decide (d=t) := by
  rw [KeptSign093.finished]
  have diff : key (contact t) true ≠ TurnWriter.pairKey site := by cases t <;> decide +kernel
  simp only [Function.update_of_ne diff]
  have dist : key (contact t) true ≠ key bend false := by cases t <;> decide +kernel
  cases d with
  | false =>
    change Function.update (fun _ => false) (key (contact false) true) true (key (contact t) true) = _
    cases t <;> decide +kernel
  | true =>
    change Function.update (Function.update (fun _ => false) (key (contact true) true) true)
      (key bend false) true (key (contact t) true) = _
    rw [Function.update_of_ne dist]; cases t <;> decide +kernel

theorem readIff (d t : Bool) (m : Memory) :
    KeptSign093.possible (read (contact t) true) (finish (ready d m)) ↔ d=t := by
  constructor
  · rintro ⟨_,_,⟨g,_⟩,_⟩
    change (finish (ready d m)).1.1 (key (contact t) true) = true at g
    simpa only [recorded,decide_eq_true_eq] using g
  · rintro rfl
    exact ⟨_,_,⟨(recorded d d m).trans (by simp),rfl⟩,rfl⟩

theorem wholeRun (d t : Bool) (m : Memory) (C : NNReal) (hr : Respects C) :
    KeptSign093.possible (offer d t) (root d m) ↔ d=t := by
  have h := (serves d m C hr).1
  constructor
  · rintro ⟨z,go⟩
    obtain ⟨cut,pre,tail⟩ := (executes_append step _ _ _ _).mp go
    have eq := (Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ h)
    exact (readIff d t m).mp ⟨z,eq ▸ tail⟩
  · intro e
    obtain ⟨z,tail⟩ := (readIff d t m).mpr e
    exact ⟨z,(executes_append step _ _ _ _).mpr ⟨_,h,tail⟩⟩

theorem addressCount (d t : Bool) : (charge (offer d t)).card =
    (if d then (if t then 5 else 6) else (if t then 5 else 4)) := by
  change (charge (((prep d).append Seeker.Coupling.trial).append (read (contact t) true))).card = _
  rw [charge_append,charge_append,Seeker.Coupling.cost.2.1,prep,charge_append,acquire,charge_append,lapCharge101]
  have mkFee (q : V3) (s : Bool) : charge (.single (make q s)) = {Sum.inl (key q s)} := by
    simp [make,key,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE]
  have rdFee (q : V3) (s : Bool) : charge (read q s) = {Sum.inl (key q s)} := by
    simp [read,key,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE]
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  cases d <;> simp only [afterTag,charge_append,lapCharge101,mkFee,rdFee] <;> cases t <;> decide +kernel

theorem commonPrice (d : Bool) (ε : NNReal) :
    Seeker.Price086.bill86 ε (offer d true) = 5*ε := by
  change ε * ((charge (offer d true)).card : NNReal) = 5*ε
  rw [addressCount]; cases d <;> norm_num <;> ring

theorem admitted (d t : Bool) (m : Memory) (C : NNReal) (hr : Respects C) :
    InClass C gTwo (root d m) ⟨gTwo,offer d t⟩ ↔ d=t ∧
    ((if d then (if t then 5 else 6) else (if t then 5 else 4) : ℕ) : NNReal) ≤ cap C gTwo := by
  change (KeptSign093.possible (offer d t) (root d m) ∧ ((charge (offer d t)).card : NNReal) ≤ _) ↔ _
  rw [wholeRun d t m C hr,addressCount]

end Astra.NativeKeeper093
