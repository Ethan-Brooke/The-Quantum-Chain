/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_trial_statements_for_source_and_receiving_circuit
title: Trial in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, Trial152.lean and its original source and build records.
statement: One completed source observation followed by a literal gate-copy and a second native NOR circuit with positive guarded reads for the proposed bits.
-/
import Definitions.Def_APFSeeker_TheTrialForSourceAndReceivingCircuit

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFOne.OccupiedFlight

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord Complete home launch)

open Seeker.Identify150 (Wiring eightWiring)

open Seeker.Recognition150 (test SameWires)

open Seeker.Circuit152 (load state)

open Seeker.Monitor152 (schedule)

namespace Seeker.Trial152

theorem appendPaid (C : NNReal) (hr : Respects C) (b : Bool) (v u : LocalWord) (s t : Room)
    (old : Complete C hr b v s) (run : Executes step u s t) (cheap : charge u ⊆ keys)
    (task : Return.satisfies C hr t) : Complete C hr b (v.append u) t := by
  obtain ⟨ran,ad,_,paid,_,_⟩ := old
  have go := (executes_append step _ _ _ _).mpr ⟨s,ran,run⟩
  have total : charge (v.append u) = keys := by
    rw [charge_append,paid,Finset.union_eq_left.mpr cheap]
  have fit := ad.2
  change calibration gTwo (charge v) ≤ cap C gTwo at fit
  rw [paid] at fit
  refine ⟨go,⟨⟨t,go⟩,?_⟩,task,total,?_,?_⟩
  · change calibration gTwo (charge (v.append u)) ≤ cap C gTwo
    rwa [total]
  · intro ε
    change ε * calibration gTwo (charge _) = 3 * ε
    rw [total,ServingMotion.exact_bill APFOne.TicksBeforePair.site,mul_comm]
  · intro j tail
    rw [Close124.fitsAfter C _ go,total]

theorem sourceListed (n : Fin 4) : (sourceEnd n).2.1 = home.2.1 :=
  (Series150.listed ..).trans (Prepare150.own ..)

theorem sourcePhase (n : Fin 4) (hp : Prepare150.atPhase 0 (Prepare150.reached 0 n.val home) 0) :
    Prepare150.atPhase 0 (sourceEnd n) 0 := Series150.phase 0 _ 0 hp 4

theorem receipt (C : NNReal) (hr : Respects C) (b : Bool) (n : Fin 4)
    (hp : Prepare150.atPhase 0 (Prepare150.reached 0 n.val home) 0)
    (orig : Complete C hr b (Series150.serial 0 n) (sourceEnd n)) (w : Wiring) :
    (InClass C gTwo (launch b) ⟨gTwo,history n w⟩ ↔ SameWires w) ∧
    (SameWires w → Complete C hr b (history n w) (Monitor152.reached (loadedEnd n) 4)) := by
  let s := sourceEnd n
  let m := loadedEnd n
  let z := Monitor152.reached m 4
  have received : state m = Hidden151.held 0 := Circuit152.loaded s (sourcePhase n hp)
  have common : m.2.1 = home.2.1 := (Circuit152.outer _ s).2.trans (sourceListed n)
  have known := Monitor152.four w scratch m (congrFun common 0) received
  have truth (good : SameWires w) : Complete C hr b (history n w) z := by
    have raw : Executes step (receive w scratch) s z :=
      ⟨m,⟨trivial,rfl⟩,(known z).mpr ⟨rfl,good⟩⟩
    have met : Return.satisfies C hr z :=
      Series150.keepsTask C hr s z ((Monitor152.endFields m 4).1.trans (Circuit152.outer _ s).1)
        (fun i => by
          rw [show z.2.1 = home.2.1 from (Monitor152.endFields m 4).2.trans common]
          exact Knock132.ownAtSettlement _ i) orig.2.2.1
    exact appendPaid C hr b _ _ s z orig raw
      (Finset.union_subset (Circuit152.cheap _) (Monitor152.scheduleCost w scratch 4)) met
  refine ⟨⟨?_,fun good => (truth good).2.1⟩,truth⟩
  rintro ⟨⟨f,run⟩,_⟩
  obtain ⟨a,first,u,⟨_,eq⟩,last⟩ := (executes_append step _ _ _ _).mp run
  obtain rfl : a = s := Trial150.sameEnd first orig.1
  change u = m at eq
  subst u
  exact ((known f).mp last).2

/-- One completed source observation followed by a literal gate-copy and a
second native NOR circuit with positive guarded reads for the proposed bits. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ ∃ n : Fin 4,
      Complete C hr b (Series150.serial 0 n) (sourceEnd n) ∧
      state (loadedEnd n) = Hidden151.held 0 ∧
      ∀ w : Wiring,
        (InClass C gTwo (launch b) ⟨gTwo,test w 0 n⟩ ↔ SameWires w) ∧
        (InClass C gTwo (launch b) ⟨gTwo,history n w⟩ ↔ SameWires w) ∧
        (SameWires w → Complete C hr b (history n w) (Monitor152.reached (loadedEnd n) 4)) := by
  obtain ⟨orig,n,hp,all⟩ := Recognition150.named C hc hr b 0
  have yes : SameWires eightWiring := fun _ => Or.inl rfl
  have pre := ((all _).2 yes).1
  rw [Recognition150.sameTest _ yes] at pre
  exact ⟨orig,n,pre,Circuit152.loaded _ (sourcePhase n hp),fun w =>
    ⟨(all w).1,(receipt C hr b n hp pre w).1,(receipt C hr b n hp pre w).2⟩⟩

end Seeker.Trial152
