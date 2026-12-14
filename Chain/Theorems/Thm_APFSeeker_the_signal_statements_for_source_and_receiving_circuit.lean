/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_signal_statements_for_source_and_receiving_circuit
title: Signal in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, Signal152.lean and its original source and build records.
statement: With one common original source service, positive target gate 0 selects the unturned source and positive target gate 1 selects the once-knocked source.
-/
import Definitions.Def_APFSeeker_TheSignalForSourceAndReceivingCircuit

set_option autoImplicit false

open LawsOfForm APFOne APFOne.OccupiedFlight APFPaper1.Continuation

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Dispatch (Room)

open Seeker.Trial150 (LocalWord Complete home launch)

open Seeker.Trial152 (sourceEnd)

open Seeker.Circuit152 (load)

open Seeker.Interface149 (Phase eight)

open Seeker.Domain089 (context89)

namespace Seeker.Signal152

/-- The same wire copies the literal forms for every raw input, not only the
Boolean readings of the phase-zero preparation. -/
theorem copies (s : Room) (i : Fin 8) :
    (act load s).2.2 (Timed150.j 1 i) = s.2.2 (Timed150.j 0 i) := by
  have address : ∀ g : Fin 8, Circuit152.inlet (Timed150.j 1 g) = Timed150.j 0 g := by decide +kernel
  exact (Circuit152.drawnCell s _).trans (congrArg s.2.2 (address i))

theorem noPriorSignal (n : Fin 4) :
    context89 (before n true).2 1 = context89 (before n false).2 1 := by
  change context89 (Knock132.afterMem 0 (sourceEnd n).2) 1 = context89 (sourceEnd n).2 1
  rw [Knock132.contextAction, knockAtCtx,Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]

theorem detectedAt (n : Fin 4) (p : Prepare150.atPhase 0 (sourceEnd n) 0)
    (turn : Bool) (i : Fin 8) : value ((delivered n turn).2.2 (Timed150.j 1 i)) = eight (phase turn) i := by
  have ph : Prepare150.atPhase 0 (before n turn) (phase turn) := by
    cases turn with
    | false => exact p
    | true => exact Prepare150.advance 0 _ 0 p
  exact (congrArg value (copies (before n turn) i)).trans
    ((Timed150.rawGate 0 i _).trans (congrFun (congrArg Prod.snd ph) i))

theorem carry (C : NNReal) (hr : Respects C) (b : Bool) (n : Fin 4)
    (base : Complete C hr b (Series150.serial 0 n) (sourceEnd n)) (turn : Bool) :
    Complete C hr b (preword n turn) (before n turn) ∧
    Complete C hr b (loaded n turn) (delivered n turn) := by
  have shownOwn (i : Fin 2) : value ((sourceEnd n).2.1 i) = true := by
    rw [Trial152.sourceListed]
    exact Knock132.ownAtSettlement _ i
  have sent : Complete C hr b (preword n turn) (before n turn) := by
    cases turn with
    | false => exact base
    | true =>
      exact Trial152.appendPaid C hr b _ _ _ _ base (Knock132.nativeRuns 0 (sourceEnd n))
        (Knock132.nativeCost 0) (Knock132.keepTask C hr 0 _ shownOwn base.2.2.1)
  have own (i : Fin 2) : value ((before n turn).2.1 i) = true := by
    cases turn with
    | false => exact shownOwn i
    | true => exact (congrArg (fun f : Fin 2 → Form => value (f i))
        (Prepare150.ownAfter 0 (sourceEnd n))).trans (shownOwn i)
  have fields := Circuit152.outer (fun j => Circuit152.cell (Circuit152.inlet j)) (before n turn)
  have task := Series150.keepsTask C hr (before n turn) (delivered n turn) fields.1
    (fun i => (congrArg (fun f : Fin 2 → Form => value (f i)) fields.2).trans (own i)) sent.2.2.1
  exact ⟨sent,Trial152.appendPaid C hr b _ _ _ _ sent ⟨_,⟨trivial,rfl⟩,rfl⟩
    (Finset.union_subset (Circuit152.cheap _) (Finset.empty_subset _)) task⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ ∃ n : Fin 4,
      Complete C hr b (Series150.serial 0 n) (sourceEnd n) ∧
      context89 (before n true).2 1 = context89 (before n false).2 1 ∧
      ∀ t : Bool,
        Complete C hr b (preword n t) (before n t) ∧ Complete C hr b (loaded n t) (delivered n t) ∧
        (∀ i, value ((delivered n t).2.2 (Timed150.j 1 i)) = eight (phase t) i) ∧
        ∀ i, let w := (loaded n t).append (target i)
          (InClass C gTwo (launch b) ⟨gTwo,w⟩ ↔ eight (phase t) i = true) ∧
          (eight (phase t) i = true → Complete C hr b w (delivered n t)) ∧ charge w = Dispatch.keys := by
  obtain ⟨orig,n,hp,base,_⟩ := Series150.named C hc hr b 0
  have at0 := Trial152.sourcePhase n hp
  refine ⟨orig,n,base,noPriorSignal n,fun t => ?_⟩
  obtain ⟨sent,got⟩ := carry C hr b n base t
  refine ⟨sent,got,detectedAt n at0 t,fun i => ?_⟩
  have bit : Cells151.bit (delivered n t) (.inr (Timed150.j 1 i)) = eight (phase t) i :=
    detectedAt n at0 t i
  simpa only [target,bit,Cells151.readCell] using
    Cells151.completeRead C hr b _ _ got (.inr (Timed150.j 1 i))

/-- With one common original source service, positive target gate 0 selects the
unturned source and positive target gate 1 selects the once-knocked source. -/
theorem twoSignals (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ ∃ n : Fin 4,
      context89 (before n true).2 1 = context89 (before n false).2 1 ∧
      Complete C hr b ((loaded n false).append (target 0)) (delivered n false) ∧
      ¬ InClass C gTwo (launch b) ⟨gTwo,(loaded n true).append (target 0)⟩ ∧
      ¬ InClass C gTwo (launch b) ⟨gTwo,(loaded n false).append (target 1)⟩ ∧
      Complete C hr b ((loaded n true).append (target 1)) (delivered n true) := by
  obtain ⟨orig,n,_,same,branches⟩ := named C hc hr b
  have on0 := (branches false).2.2.2 0
  have off0 := (branches true).2.2.2 0
  have off1 := (branches false).2.2.2 1
  have on1 := (branches true).2.2.2 1
  exact ⟨orig,n,same,on0.2.1 rfl,fun h => Bool.false_ne_true (off0.1.mp h),
    fun h => Bool.false_ne_true (off1.1.mp h),on1.2.1 rfl⟩

end Seeker.Signal152
