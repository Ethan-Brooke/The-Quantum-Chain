/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_far_signal_statements_for_source_and_receiving_circuit
title: Far signal in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, FarSignal152.lean and its original source and build records.
statement: Same positive probe of gate zero, on the same offered flight, distinguishes the two source interventions. The once-knocked arm still completes both homes and the copy; its attempted positive read does not execute.
-/
import Definitions.Def_APFSeeker_TheFarSignalForSourceAndReceivingCircuit

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFOne.TurnWriter APFOne.OccupiedFlight

open APFOne.TicksBeforePair (site)

open APFMark.Inside (secondOf)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord Complete launch home)

open Seeker.Trial152 (sourceEnd)

open Seeker.Signal152 (preword before phase target)

open Seeker.Circuit152 (load)

open Seeker.TwoHomes145 (remote extra)

open Seeker.RemoteCut152 (remoteEnd)

open Seeker.FarCircuit152 (travel)

open Seeker.Pair083 (named83)

namespace Seeker.FarSignal152

private theorem gridAfter (k : Fin 2) (s : Room) : (Knock132.after k s).1 = s.1 := rfl

private theorem noKnock (n : Fin 4) : before n false = sourceEnd n := rfl

private theorem oneKnock (n : Fin 4) : before n true = Knock132.after 0 (sourceEnd n) := rfl

private theorem firstFinish (n : Fin 4) : sourceEnd n = Rings152.finish 0 n home := rfl

private theorem branchGrid (n : Fin 4) (t : Bool) : (before n t).1 = (sourceEnd n).1 :=
  Bool.rec (motive := fun a => (before n a).1 = (sourceEnd n).1)
    (congrArg (fun s : Room => s.1) (noKnock n))
    ((congrArg (fun s : Room => s.1) (oneKnock n)).trans (gridAfter 0 (sourceEnd n))) t

/-- The native source knock preserves the full grid and both branches start
the same spatial flight with identical grid states. -/
theorem launchGrid (n : Fin 4) (t : Bool) : (before n t).1 = (Derivation.flatFinish named83).1 := by
  exact (branchGrid n t).trans ((congrArg (fun s : Room => s.1) (firstFinish n)).trans
    (RemoteTrial152.firstGrid 0 n))

/-- Literal destination gate data agree between the two branches before the
copy; no incoming bit is placed in the destination in advance. -/
theorem priorGates (n : Fin 4) (i : Fin 8) :
    (remoteEnd (before n true)).2.2 (Timed150.j 1 i) =
    (remoteEnd (before n false)).2.2 (Timed150.j 1 i) := by
  rw [FarCircuit152.rawTravel,FarCircuit152.rawTravel]
  have eq := (APFMark.Wired.a_knock_of_the_first_place_is_a_knock_of_its_part_and_leaves_the_other_part
    (sourceEnd n).2).2
  exact congrFun (congrArg Prod.snd eq) i.succ

theorem arrives (n : Fin 4) (p : Prepare150.atPhase 0 (sourceEnd n) 0) (t : Bool) (i : Fin 8) :
    value ((room n t).2.2 (Timed150.j 1 i)) = Interface149.eight (phase t) i := by
  have eq := (FarCircuit152.rawCopy (before n t) i).trans (Signal152.copies (before n t) i).symm
  exact (congrArg value eq).trans (Signal152.detectedAt n p t i)

private theorem receiptOf (C : NNReal) (hr : Respects C) (b : Bool) (w : LocalWord) (z : Room)
    (go : Executes step w (launch b) z) (paid : charge w = insert extra keys)
    (tasks : ∀ p, p = site ∨ p = remote → ∀ d ∈ (alignTwo C hr p).carried, d.val (Return.cls C z) = true) :
    Receipt C hr b w z := by
  have amount : calibration gTwo (charge w) = 4 := by rw [paid,TwoHomes145.size]
  refine ⟨go,?_,tasks,paid,?_,?_⟩
  · change ((∃ y, Executes step w (launch b) y) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [amount,and_iff_right ⟨z,go⟩]
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [amount,mul_comm]
  · intro g suffix
    simpa only [paid] using Close124.fitsAfter C w go suffix

theorem transported (C : NNReal) (hr : Respects C) (b : Bool) (n : Fin 4) (t : Bool)
    (good : Complete C hr b (preword n t) (before n t)) :
    Receipt C hr b (deliver n t) (room n t) := by
  let s := before n t
  have outer := Circuit152.outer (fun j => Circuit152.cell (Circuit152.inlet j)) (remoteEnd s)
  have pay : charge (deliver n t) = insert extra keys := by
    have last : charge (Word.single load) ⊆ keys := Finset.union_subset (Circuit152.cheap _) (Finset.empty_subset _)
    rw [deliver,charge_append,charge_append,good.2.2.2.1,FarCircuit152.travelKeys]
    exact Finset.union_eq_left.mpr (last.trans (Finset.subset_insert _ _))
  have go : Executes step (deliver n t) (launch b) (room n t) := (executes_append step _ _ _ _).mpr
    ⟨_,(executes_append step _ _ _ _).mpr ⟨_,good.1,FarCircuit152.travels named83 s (launchGrid n t)⟩,
      _,⟨trivial,rfl⟩,rfl⟩
  apply receiptOf C hr b _ _ go pay
  apply RemoteCut152.bothTasks C hr named83 s _ (launchGrid n t)
  · exact outer.1.trans (Return.pairRun Return.order _).2.2.1.symm
  · intro j
    exact (congrArg (fun f : Fin 2 → Form => value (f j)) outer.2).trans (RemoteCut152.drawn s j)

theorem targetRunsIff (n : Fin 4) (t : Bool) (i : Fin 8) (p : Prepare150.atPhase 0 (sourceEnd n) 0)
    (z : Room) : Executes step (target i) (room n t) z ↔
      Interface149.eight (phase t) i = true ∧ z = room n t := by
  rw [Signal152.target,Tap150.runIff,arrives n p]

theorem offered (C : NNReal) (hr : Respects C) (b : Bool) (n : Fin 4) (t : Bool) (i : Fin 8)
    (p : Prepare150.atPhase 0 (sourceEnd n) 0) (done : Receipt C hr b (deliver n t) (room n t)) :
    (InClass C gTwo (launch b) ⟨gTwo,ask n t i⟩ ↔ Interface149.eight (phase t) i = true ∧ 4 ≤ cap C gTwo) ∧
    (Interface149.eight (phase t) i = true → Receipt C hr b (ask n t i) (room n t)) := by
  have cheap := (Tap150.cost (Timed150.j 1 i)).trans (Finset.subset_insert extra keys)
  have union : insert extra keys ∪ charge (target i) = insert extra keys := Finset.union_eq_left.mpr cheap
  have pay : charge (ask n t i) = insert extra keys := by rw [ask,charge_append,done.2.2.2.1,union]
  have read := targetRunsIff n t i p
  constructor
  · rw [ask,done.2.2.2.2.2 (target i),union,TwoHomes145.size]
    apply and_congr_left
    intro _
    exact ⟨fun ⟨z,r⟩ => ((read z).mp r).1,fun yes => ⟨_,(read _).mpr ⟨yes,rfl⟩⟩⟩
  · intro yes
    exact receiptOf C hr b _ _
      ((executes_append step _ _ _ _).mpr ⟨_,done.1,(read _).mpr ⟨yes,rfl⟩⟩) pay done.2.2.1

/-- Same positive probe of gate zero, on the same offered flight, distinguishes
the two source interventions. The once-knocked arm still completes both homes
and the copy; its attempted positive read does not execute. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    (⟨gTwo,alignTwo C hr remote⟩ ∈ actualJointTwo C hr remote) ∧
    (∃ pr : Pr gTwo, pr.val = ⟨gTwo,writeServe remote⟩ ∧
      pr ∈ Retarget.joints C hr gTwo (alignTwo C hr remote).carried) ∧
    ∃ n : Fin 4, Complete C hr b (Series150.serial 0 n) (sourceEnd n) ∧
      (∀ i, (remoteEnd (before n true)).2.2 (Timed150.j 1 i) =
          (remoteEnd (before n false)).2.2 (Timed150.j 1 i)) ∧
      (∀ t, Complete C hr b (preword n t) (before n t) ∧ Receipt C hr b (deliver n t) (room n t) ∧
        ∀ i, (InClass C gTwo (launch b) ⟨gTwo,ask n t i⟩ ↔ Interface149.eight (phase t) i = true ∧ 4 ≤ cap C gTwo) ∧
          (Interface149.eight (phase t) i = true → Receipt C hr b (ask n t i) (room n t))) ∧
      Receipt C hr b (ask n false 0) (room n false) ∧ ¬ InClass C gTwo (launch b) ⟨gTwo,ask n true 0⟩ ∧
      Receipt C hr b (ask n true 1) (room n true) ∧ ¬ InClass C gTwo (launch b) ⟨gTwo,ask n false 1⟩ := by
  obtain ⟨orig,n,hp,base,_⟩ := Series150.named C hc hr b 0
  have ph := Trial152.sourcePhase n hp
  have done (t : Bool) := transported C hr b n t (Signal152.carry C hr b n base t).1
  have answer (t : Bool) (i : Fin 8) := offered C hr b n t i ph (done t)
  exact ⟨orig,Set.mem_singleton _,Anchored130.writerProtocol C hr remote,n,base,priorGates n,
    fun t => ⟨(Signal152.carry C hr b n base t).1,done t,answer t⟩,
    (answer false 0).2 rfl,fun h => Bool.false_ne_true (((answer true 0).1.mp h).1),
    (answer true 1).2 rfl,fun h => Bool.false_ne_true (((answer false 1).1.mp h).1)⟩

end Seeker.FarSignal152
