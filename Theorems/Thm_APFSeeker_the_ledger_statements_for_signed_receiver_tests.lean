/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 161
name: APFSeeker_the_ledger_statements_for_signed_receiver_tests
title: Ledger in the signed receiver tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 161, Ledger161.lean and its original source and build records.
statement: A positive test starts at the actual seven-address finish and executes through the new make, repeated read and native clock realignment.
-/
import Definitions.Def_APFSeeker_TheLedgerForSignedReceiverTests

set_option autoImplicit false

namespace Seeker.Ledger161

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.TicksBeforePair (site)

open Seeker.Word161

open Seeker.Ledger160 (seven)

theorem fresh (flipped : Bool) : addr 10 (port flipped) false ∉ seven .across := by
  unfold seven Ledger160.six Receiver148.paid
  rw [show Dispatch.keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  cases flipped <;> simp [addr,key,port,Ledger160.detectorAddr,Ledger160.pickupAddr,Word160.detectorKey,
    Word160.pickupKey,Word160.detector,Word160.pickup,Receiver148.pickupAddr,Receiver148.detectorAddr,
    Receiver148.pickupKey,Receiver148.detectorKey,Receiver148.pickup,Receiver148.detector,
    TiedGrid.wayRec,TiedGrid.pairRec,TwoWaysGrid.recAt,inlE,inrE]

theorem price (n : Nat) (p : V3) (side : Bool) (newKey : addr n p side ∉ seven .across) :
    calibration gTwo (paid n p side) = 8 := by
  have old := (Ledger160.price .across).2
  change ((seven .across).card : NNReal) = 7 at old
  change ((insert (addr n p side) (seven .across)).card : NNReal) = 8
  rw [Finset.card_insert_of_notMem newKey]
  push_cast
  rw [old]
  norm_num

theorem union (k : Fin 2) (n : Nat) (p : V3) (side : Bool)
    (old : charge (Word160.full .across k) = seven .across) :
    charge (whole k n p side) = paid n p side := by
  rw [whole,charge_append,old,cost,Finset.union_comm,Finset.singleton_union]
  rfl

theorem keepTask (C : NNReal) (hr : Respects C) (n : Nat) (p : V3) (side : Bool)
    (x : StQ gTwo) (old : Return.satisfies C hr (x.1.1,x.2)) :
    let y := terminal n p side x
    Return.satisfies C hr (y.1.1,y.2) := by
  intro y t ht
  have required := old t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val (x.1.1,x.2) = true at required
  change d.val _ = true
  rcases Finset.mem_insert.mp hd with eq | rest
  · subst d
    change (terminal n p side x).1.1.1 (TiedGrid.pairRec (0,0) site false) = true
    rw [(data n p side x).1,Function.update_of_ne (by simp [key,TiedGrid.pairRec,TiedGrid.wayRec])]
    exact required
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp rest
    change APFMark.Inside.sideAt _ _ j (terminal n p side x).2 = true
    rw [(data n p side x).2]
    exact required

theorem keepEntry (n : Nat) (p : V3) (side : Bool) (x : StQ gTwo) (r : TiedGrid.Rc)
    (on : x.1.1.1 r = true) : (terminal n p side x).1.1.1 r = true := by
  rw [(data n p side x).1]
  by_cases h : r = key n p side
  · rw [h,Function.update_self]
  · rw [Function.update_of_ne h,on]

theorem newEntry (n : Nat) (p : V3) (side : Bool) (x : StQ gTwo) :
    (terminal n p side x).1.1.1 (key n p side) = true := by
  rw [(data n p side x).1,Function.update_self]

/-- A positive test starts at the actual seven-address finish and executes through
the new make, repeated read and native clock realignment. -/
theorem extend (C : NNReal) (hr : Respects C) (k : Fin 2) (n : Nat) (p : V3) (side : Bool)
    (x y : StQ gTwo) (prior : Executes stepQO (Word160.full .across k) x y)
    (old : charge (Word160.full .across k) = seven .across)
    (met : Return.satisfies C hr (y.1.1,y.2))
    (one : y.1.1.1 Receiver148.detectorKey = true)
    (two : y.1.1.1 (Word160.detectorKey .across) = true)
    (freshKey : addr n p side ∉ seven .across) :
    let w := whole k n p side
    let z := terminal n p side y
    (∀ t, Executes stepQO w x t ↔ active n p side y ∧ t = z) ∧
    charge w = paid n p side ∧ (∀ ε : NNReal, Price086.bill86 ε w = 8*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ active n p side y ∧ 8 ≤ cap C gTwo) ∧
    (active n p side y → Return.satisfies C hr (z.1.1,z.2) ∧
      z.1.1.1 Receiver148.detectorKey = true ∧ z.1.1.1 (Word160.detectorKey .across) = true ∧
      z.1.1.1 (key n p side) = true ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,w.append u⟩ ↔
        (∃ t, Executes stepQO u z t) ∧ calibration gTwo (paid n p side ∪ charge u) ≤ cap C gTwo) := by
  intro w z
  have wholeRun (t : StQ gTwo) : Executes stepQO w x t ↔ active n p side y ∧ t = z := by
    change Executes stepQO ((Word160.full .across k).append (response n p side)) x t ↔ _
    rw [executes_append]
    constructor
    · rintro ⟨mid,hx,ht⟩
      have eq := Trial142.uniqueEnd _ hx prior
      subst mid
      exact (run n p side y t).mp ht
    · intro good
      exact ⟨y,prior,(run n p side y t).mpr good⟩
  have keys : charge w = paid n p side := union k n p side old
  have cost8 : calibration gTwo (charge w) = 8 := keys ▸ price n p side freshKey
  refine ⟨wholeRun,keys,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = 8*ε
    rw [cost8,mul_comm]
  · change ((∃ t, Executes stepQO w x t) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [cost8]
    constructor
    · rintro ⟨⟨t,ht⟩,budget⟩
      exact ⟨((wholeRun t).mp ht).1,budget⟩
    · rintro ⟨good,budget⟩
      exact ⟨⟨z,(wholeRun z).mpr ⟨good,rfl⟩⟩,budget⟩
  · intro good
    refine ⟨keepTask C hr n p side y met,keepEntry n p side y _ one,keepEntry n p side y _ two,
      newEntry n p side y,?_⟩
    intro g u
    simpa only [keys] using Trial142.suffix C w ((wholeRun z).mpr ⟨good,rfl⟩) u

end Seeker.Ledger161
