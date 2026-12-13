/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_the_trial_statements_for_perpendicular_strip_reading
title: Trial in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, Trial148.lean and its original source and build records.
statement: Exact positive acquisition after the original service, with both fresh keys priced.
-/
import Theorems.Thm_APFSeeker_the_receiver_statements_for_perpendicular_strip_reading
import Theorems.Thm_APFSeeker_the_probe_statements_for_perpendicular_strip_reading
import Theorems.Thm_APFSeeker_the_rect_probe_statements_for_perpendicular_strip_reading

set_option autoImplicit false

namespace Seeker.Trial148

open APFPaper1.Continuation APFPaper6 APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served reached context)

open Seeker.Pair083 (named83)

open Seeker.Receiver148

theorem pickupRuns (L : LinksQ) (k : Fin 2) :
    runsQO pick (reached 8 (liftRoom L (served k))) := by
  change TwoWaysGrid.openFirstAt pickup false (reached 8 (liftRoom L (served k))).1.1.2
  rw [Trial142.physicalField]
  exact Probe148.openPickup L

private theorem tickField (n : Nat) (s : StQ (context n)) :
    (actQO (Trial142.tick n) s).1.1.2 = APFSib.Links.tickFirstThrough (Trial142.clock n + 1)
      (s.1.2.1 (Trial142.clock n + 1)) s.1.1.2 := rfl

private theorem tickLinks (n : Nat) (s : StQ (context n)) :
    (actQO (Trial142.tick n) s).1.2.1 = s.1.2.1 := rfl

private theorem legField (u : StQ (context 8)) :
    (propagate (actQO pick u)).1.1.2 = RectProbe148.leg u.1.2.1 u.1.1.2 := by
  simp only [propagate,tickField,tickLinks]
  rfl

theorem guard (A : ℤ → ℤ → ZMod 4) (k : Fin 2) :
    let L := Patterns139.links A
    let z := liftRoom L (served k)
    runsQO make (cut z) ↔ Rect616.vertical L 2 0 0 ≠ 0 := by
  intro L z
  change TwoWaysGrid.openFirstAt RectProbe148.detector false (propagate (actQO pick (reached 8 z))).1.1.2 ↔ _
  rw [legField]
  have same : (reached 8 z).1.2.1 = L := congrArg Prod.fst (Trial142.carried 8 z).2.2
  rw [same,RectProbe148.reads]
  exact and_iff_right (pickupRuns L k)

theorem freshEntries (L : LinksQ) (k : Fin 2) :
    let z := liftRoom L (served k)
    z.1.1.1 pickupKey = false ∧ z.1.1.1 detectorKey = false ∧
    (cut z).1.1.1 pickupKey = true ∧ (cut z).1.1.1 detectorKey = false := by
  intro z
  have different : detectorKey ≠ pickupKey := by decide
  rw [(atCut z).1,Function.update_self,Function.update_of_ne different]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem joinRun {g h j : Ctx} (p : Word Fr g h) (q : Word Fr h j)
    {x : StQ g} {y : StQ h} {z : StQ j}
    (first : Executes stepQO p x y) (second : Executes stepQO q y z) :
    Executes stepQO (p.append q) x z :=
  (executes_append stepQO p q x z).mpr ⟨y,first,second⟩

private theorem joinIff {g h j : Ctx} (p : Word Fr g h) (q : Word Fr h j)
    {x : StQ g} {y : StQ h} (z : StQ j) (active : Prop)
    (first : Executes stepQO p x y)
    (second : ∀ t, Executes stepQO q y t ↔ active ∧ t = z) (t : StQ j) :
    Executes stepQO (p.append q) x t ↔ active ∧ t = z := by
  rw [executes_append]
  constructor
  · rintro ⟨m,hm,ht⟩
    have e := Trial142.uniqueEnd p hm first
    subst m
    exact (second _).mp ht
  · intro h
    exact ⟨_,first,(second _).mpr h⟩

private theorem spentOn (p : Word Fr gTwo gTwo) (old : charge p = Dispatch.keys) :
    charge (p.append toCut) = insert pickupAddr Dispatch.keys ∧ charge (p.append scan) = paid := by
  rw [charge_append,charge_append,old,charges.1,charges.2]
  constructor
  · rw [Finset.union_comm,Finset.singleton_union]
  · ext r
    simp [paid]

private theorem originalParts (C : NNReal) (hr : Respects C) (b : Bool) (k : Fin 2)
    (service : HeldGrid138.OriginalRun C hr b k) :
    Return.satisfies C hr (served k) ∧ charge (Knock132.wholeWord k) = Dispatch.keys := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,task,_,spent,_,_⟩ := service
  exact ⟨task,spent⟩

private theorem liftTask (C : NNReal) (hr : Respects C) (L : LinksQ) (s : St gTwo)
    (ht : Return.satisfies C hr s) : Return.satisfies C hr ((liftRoom L s).1.1,(liftRoom L s).2) := ht

private theorem earlyClass (C : NNReal) (p : Word Fr gTwo (context 13)) {x : StQ gTwo}
    {z : StQ (context 13)} (run : Executes stepQO p x z)
    (spent : charge p = insert pickupAddr Dispatch.keys) :
    InClassQO C gTwo x ⟨context 13,p⟩ ↔ 4 ≤ cap C gTwo := by
  change ((∃ t, Executes stepQO p x t) ∧ calibration gTwo (charge p) ≤ _) ↔ _
  rw [spent,costs.1]
  exact and_iff_right ⟨z,run⟩

private theorem priced (C : NNReal) (p : Word Fr gTwo gTwo) (x z : StQ gTwo) (active : Prop)
    (run : ∀ t, Executes stepQO p x t ↔ active ∧ t = z) (spent : charge p = paid) :
    (∀ ε : NNReal, Price086.bill86 ε p = 5*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,p⟩ ↔ active ∧ 5 ≤ cap C gTwo) ∧
    (active → ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,p.append u⟩ ↔
      (∃ t, Executes stepQO u z t) ∧ calibration gTwo (paid ∪ charge u) ≤ cap C gTwo) := by
  refine ⟨?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge p) = 5 * ε
    rw [spent,costs.2,mul_comm]
  · change ((∃ t, Executes stepQO p x t) ∧ calibration gTwo (charge p) ≤ _) ↔ _
    rw [spent,costs.2]
    constructor
    · rintro ⟨⟨t,h⟩,budget⟩
      exact ⟨((run t).mp h).1,budget⟩
    · rintro ⟨h,budget⟩
      exact ⟨⟨z,(run z).mpr ⟨h,rfl⟩⟩,budget⟩
  · intro h t u
    simpa only [spent] using Trial142.suffix C p ((run z).mpr ⟨h,rfl⟩) u

/-- The common experiment starts before the unchanged B06 service. On every input the
pickup executes; the final successful native make and reread require the fifth key. -/
theorem bundle (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) (L : LinksQ) (active : Prop)
    (hMid : Executes stepQO toCut (liftRoom L (served k)) (cut (liftRoom L (served k))))
    (hScan : ∀ t, Executes stepQO scan (liftRoom L (served k)) t ↔
      active ∧ t = finish (liftRoom L (served k))) :
    let x := liftRoom L (start site b named83)
    let z := liftRoom L (served k)
    let serviceWord := Knock132.wholeWord k
    let early := serviceWord.append toCut
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO serviceWord x z ∧ InClassQO C gTwo x ⟨gTwo,serviceWord⟩ ∧
    Executes stepQO early x (cut z) ∧ charge early = insert pickupAddr Dispatch.keys ∧
    (InClassQO C gTwo x ⟨context 13,early⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ t, Executes stepQO (full k) x t ↔ active ∧ t = finish z) ∧
    charge (full k) = paid ∧ (∀ ε : NNReal, Price086.bill86 ε (full k) = 5*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,full k⟩ ↔ active ∧ 5 ≤ cap C gTwo) ∧
    (active → Return.satisfies C hr ((finish z).1.1,(finish z).2) ∧
      (finish z).1.1.1 pickupKey = true ∧ (finish z).1.1.1 detectorKey = true ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(full k).append u⟩ ↔
        (∃ t, Executes stepQO u (finish z) t) ∧
        calibration gTwo (paid ∪ charge u) ≤ cap C gTwo) := by
  intro x z serviceWord early
  obtain ⟨service,allLinks⟩ := TrialField140.named C hc hr b k
  obtain ⟨before,ad,_⟩ := allLinks L
  obtain ⟨task,old⟩ := originalParts C hr b k service
  obtain ⟨four,five⟩ := spentOn serviceWord old
  have two := joinRun serviceWord toCut before hMid
  have whole := joinIff serviceWord scan (finish z) active before hScan
  obtain ⟨bill,capacity,future⟩ := priced C (full k) x (finish z) active whole five
  have keepAll := Receiver148.task C hr z (liftTask C hr L (served k) task)
  exact ⟨service,before,ad,two,four,earlyClass C early two four,whole,five,bill,capacity,
    fun a => ⟨keepAll,(retained z).1,(retained z).2,fun u => future a u⟩⟩

/-- Exact positive acquisition after the original service, with both fresh keys priced. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (A : ℤ → ℤ → ZMod 4) :
    let L := Patterns139.links A
    let x := liftRoom L (start site b named83)
    let z := liftRoom L (served k)
    let serviceWord := Knock132.wholeWord k
    let early := serviceWord.append toCut
    let active := Rect616.vertical L 2 0 0 ≠ 0
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO serviceWord x z ∧ InClassQO C gTwo x ⟨gTwo,serviceWord⟩ ∧
    Executes stepQO early x (cut z) ∧ charge early = insert pickupAddr Dispatch.keys ∧
    (InClassQO C gTwo x ⟨context 13,early⟩ ↔ 4 ≤ cap C gTwo) ∧
    (∀ t, Executes stepQO (full k) x t ↔ active ∧ t = finish z) ∧
    charge (full k) = paid ∧ (∀ ε : NNReal, Price086.bill86 ε (full k) = 5*ε) ∧
    (InClassQO C gTwo x ⟨gTwo,full k⟩ ↔ active ∧ 5 ≤ cap C gTwo) ∧
    (active → Return.satisfies C hr ((finish z).1.1,(finish z).2) ∧
      (finish z).1.1.1 pickupKey = true ∧ (finish z).1.1.1 detectorKey = true ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(full k).append u⟩ ↔
        (∃ t, Executes stepQO u (finish z) t) ∧
        calibration gTwo (paid ∪ charge u) ≤ cap C gTwo) :=
  bundle C hc hr b k _ _ (reaches _ (pickupRuns _ k)) (fun t =>
    (observed _ (pickupRuns _ k) t).trans (and_congr_left (fun _ => guard A k)))

end Seeker.Trial148
