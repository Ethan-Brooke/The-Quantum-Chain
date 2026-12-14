/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 160
name: APFSeeker_the_trial_statements_for_serial_rectangle_readings
title: Trial in the serial rectangle readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 160, Trial160.lean and its original source and build records.
statement: Both words start before the original service. The second pickup acts on the actual output of the first positive write on that history. The closing two reads query the new entry and the first entry in the very same native book.
-/
import Theorems.Thm_APFSeeker_the_ledger_statements_for_serial_rectangle_readings
import Theorems.Thm_APFSeeker_the_path_statements_for_serial_rectangle_readings

set_option autoImplicit false

namespace Seeker.Trial160

open APFPaper1.Continuation APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served context)

open Seeker.Pair083 (named83)

open Seeker.Word160

open Seeker.Ledger160 (sample finish six seven)

private theorem prefixClass {g : Ctx} (C n : NNReal) (p : Word Fr gTwo g)
    {x : StQ gTwo} {y : StQ g} (run : Executes stepQO p x y)
    (price : calibration gTwo (charge p) = n) :
    InClassQO C gTwo x ⟨g,p⟩ ↔ n ≤ cap C gTwo := by
  change ((∃ y, Executes stepQO p x y) ∧ calibration gTwo (charge p) ≤ _) ↔ _
  rw [price]
  exact and_iff_right ⟨y,run⟩

private theorem originalParts (C : NNReal) (hr : Respects C) (b : Bool) (k : Fin 2)
    (service : HeldGrid138.OriginalRun C hr b k) :
    Return.satisfies C hr (served k) ∧ charge (Knock132.wholeWord k) = Dispatch.keys := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,task,_,spent,_,_⟩ := service
  exact ⟨task,spent⟩

private theorem originalPrefix (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (k : Fin 2) (A : ℤ → ℤ → ZMod 4) :
    let L := Patterns139.links A
    let x := liftRoom L (start site b named83)
    let z := liftRoom L (served k)
    let p := Knock132.wholeWord k
    HeldGrid138.OriginalRun C hr b k ∧ Executes stepQO p x z ∧ InClassQO C gTwo x ⟨gTwo,p⟩ ∧
      Executes stepQO (p.append Receiver148.toCut) x (Receiver148.cut z) := by
  intro L x z p
  have h := Trial148.named C hc hr b k A
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

private theorem liftTask (C : NNReal) (hr : Respects C) (L : LinksQ) (s : St gTwo)
    (ht : Return.satisfies C hr s) : Return.satisfies C hr ((liftRoom L s).1.1,(liftRoom L s).2) := ht

private theorem joinIff {g h j : Ctx} (p : Word Fr g h) (q : Word Fr h j)
    (x : StQ g) (y : StQ h) (z : StQ j) (active : Prop)
    (prior : Executes stepQO p x y)
    (later : ∀ t, Executes stepQO q y t ↔ active ∧ t = z) (t : StQ j) :
    Executes stepQO (p.append q) x t ↔ active ∧ t = z := by
  rw [executes_append]
  constructor
  · rintro ⟨m,hm,tail⟩
    have eq := Trial142.uniqueEnd p hm prior
    subst m
    exact (later _).mp tail
  · intro a
    exact ⟨y,prior,(later t).mpr a⟩

private theorem complete (r : Route) (k : Fin 2) (x z : StQ gTwo) (active : Prop)
    (midRun : Executes stepQO (toSecond r k) x (sample r z))
    (test : runsQO (make r) (sample r z) ↔ active) (y : StQ gTwo) :
    Executes stepQO (full r k) x y ↔ active ∧ y = finish r z :=
  joinIff (toSecond r k) (closing r) x (sample r z) (finish r z) active midRun
    (fun t => (closeIff r (sample r z) (Ledger160.firstBit r z) t).trans
      (and_congr_left (fun _ => test))) y

private theorem priced (C : NNReal) (p : Word Fr gTwo gTwo) (x z : StQ gTwo)
    (active : Prop) (paid : Finset (Rec gTwo)) (spent : charge p = paid)
    (cost : calibration gTwo paid = 7)
    (run : ∀ y, Executes stepQO p x y ↔ active ∧ y = z) :
    (∀ ε : NNReal, Price086.bill86 ε p = 7*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,p⟩ ↔ active ∧ 7 ≤ cap C gTwo) ∧
    (active → ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,p.append u⟩ ↔
      (∃ t, Executes stepQO u z t) ∧ calibration gTwo (paid ∪ charge u) ≤ cap C gTwo) := by
  refine ⟨?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge p) = 7 * ε
    rw [spent,cost,mul_comm]
  · change ((∃ y, Executes stepQO p x y) ∧ calibration gTwo (charge p) ≤ _) ↔ _
    rw [spent,cost]
    constructor
    · rintro ⟨⟨y,hy⟩,budget⟩
      exact ⟨((run y).mp hy).1,budget⟩
    · rintro ⟨good,budget⟩
      exact ⟨⟨z,(run z).mpr ⟨good,rfl⟩⟩,budget⟩
  · intro good h u
    simpa only [spent] using Trial142.suffix C p ((run z).mpr ⟨good,rfl⟩) u

private theorem routeResult (r : Route) (k : Fin 2) (C : NNReal) (hr : Respects C)
    (A : ℤ → ℤ → ZMod 4) (x z : StQ gTwo)
    (links : z.1.2.1 = Patterns139.links A)
    (before : Return.satisfies C hr (z.1.1,z.2)) (spent : charge (Knock132.wholeWord k) = Dispatch.keys)
    (early : Executes stepQO ((Knock132.wholeWord k).append Receiver148.toCut) x (Receiver148.cut z))
    (h : runsQO Receiver148.make (Receiver148.cut z)) :
    let active := RouteField160.reading r (Patterns139.links A) ≠ 0
    Executes stepQO (toPickup r k) x (arrived r (written z)) ∧
    charge (toPickup r k) = Receiver148.paid ∧
    (InClassQO C gTwo x ⟨context 14,toPickup r k⟩ ↔ 5 ≤ cap C gTwo) ∧
    Executes stepQO (toSecond r k) x (sample r z) ∧ charge (toSecond r k) = six r ∧
    (InClassQO C gTwo x ⟨context 19,toSecond r k⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ y, Executes stepQO (full r k) x y ↔ active ∧ y = finish r z) ∧
    charge (full r k) = seven r ∧ (∀ ε : NNReal, Price086.bill86 ε (full r k) = 7*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,full r k⟩ ↔ active ∧ 7 ≤ cap C gTwo) ∧
    (active → Return.satisfies C hr ((finish r z).1.1,(finish r z).2) ∧
      (finish r z).1.1.1 Receiver148.detectorKey = true ∧
      (finish r z).1.1.1 (detectorKey r) = true ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(full r k).append u⟩ ↔
        (∃ t, Executes stepQO u (finish r z) t) ∧
          calibration gTwo (seven r ∪ charge u) ≤ cap C gTwo) := by
  intro active
  obtain ⟨pickupRun,midRun,test⟩ := Path160.fromCut r k A x z links early h
  obtain ⟨atPick,atTest,atEnd⟩ := Ledger160.charges r k spent
  have five : calibration gTwo (charge (toPickup r k)) = 5 := atPick ▸ Receiver148.costs.2
  have sixCost : calibration gTwo (charge (toSecond r k)) = 6 := atTest ▸ (Ledger160.price r).1
  have whole := complete r k x z active midRun test
  obtain ⟨bill,admission,future⟩ := priced C (full r k) x (finish r z) active (seven r) atEnd (Ledger160.price r).2 whole
  exact ⟨pickupRun,atPick,prefixClass C 5 _ pickupRun five,midRun,atTest,
    prefixClass C 6 _ midRun sixCost,whole,atEnd,bill,admission,fun a =>
    ⟨Ledger160.task r z C hr before,(Ledger160.both r z).1,(Ledger160.both r z).2,fun u => future a u⟩⟩

/-- Both words start before the original service. The second pickup acts on the
actual output of the first positive write on that history. The closing two reads
query the new entry and the first entry in the very same native book. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (r : Route) (A : ℤ → ℤ → ZMod 4)
    (hfirst : Rect616.vertical (Patterns139.links A) 2 0 0 ≠ 0) :
    let L := Patterns139.links A
    let x := liftRoom L (start site b named83)
    let z := liftRoom L (served k)
    let active := RouteField160.reading r L ≠ 0
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (Knock132.wholeWord k) x z ∧ InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    Executes stepQO (toPickup r k) x (arrived r (written z)) ∧
    charge (toPickup r k) = Receiver148.paid ∧
    (InClassQO C gTwo x ⟨context 14,toPickup r k⟩ ↔ 5 ≤ cap C gTwo) ∧
    Executes stepQO (toSecond r k) x (sample r z) ∧ charge (toSecond r k) = six r ∧
    (InClassQO C gTwo x ⟨context 19,toSecond r k⟩ ↔ 6 ≤ cap C gTwo) ∧
    (∀ y, Executes stepQO (full r k) x y ↔ active ∧ y = finish r z) ∧
    charge (full r k) = seven r ∧ (∀ ε : NNReal, Price086.bill86 ε (full r k) = 7*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,full r k⟩ ↔ active ∧ 7 ≤ cap C gTwo) ∧
    (active → Return.satisfies C hr ((finish r z).1.1,(finish r z).2) ∧
      (finish r z).1.1.1 Receiver148.detectorKey = true ∧
      (finish r z).1.1.1 (detectorKey r) = true ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(full r k).append u⟩ ↔
        (∃ t, Executes stepQO u (finish r z) t) ∧
          calibration gTwo (seven r ∪ charge u) ≤ cap C gTwo) := by
  intro L x z active
  obtain ⟨original,service,serviceAdm,early⟩ := originalPrefix C hc hr b k A
  obtain ⟨before,spent⟩ := originalParts C hr b k original
  exact ⟨original,service,serviceAdm,routeResult r k C hr A x z rfl (liftTask C hr L (served k) before)
    spent early ((Trial148.guard A k).mpr hfirst)⟩

end Seeker.Trial160
