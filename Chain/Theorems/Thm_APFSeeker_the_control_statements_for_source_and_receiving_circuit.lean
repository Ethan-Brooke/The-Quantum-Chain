/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 152
name: APFSeeker_the_control_statements_for_source_and_receiving_circuit
title: Control in the source and receiving circuit
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 152, Control152.lean and its original source and build records.
statement: The old whole-wiring obstruction uses off-held states. These two particular controls are reached by actual native words from one common prepared receiver.
-/
import Definitions.Def_APFSeeker_TheControlForSourceAndReceivingCircuit

set_option autoImplicit false

open LawsOfForm APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFMark.Inside

open Seeker.Dispatch (Room keys)

open Seeker.Circuit152 (state slot cell native pulse load)

open Seeker.Trial150 (LocalWord Complete launch home)

open Seeker.Trial152 (sourceEnd loadedEnd scratch)

open Seeker.Identify150 (eightWiring)

open Seeker.Interface149 (Phase)

namespace Seeker.Control152

theorem resetState (s : Room) : state (act resetGate s) = Function.update (state s) 9 false := by
  have inj : Function.Injective slot := fun i j e => Option.some.inj ((Circuit152.lookup i).symm.trans
    ((congrArg Circuit152.address e).trans (Circuit152.lookup j)))
  funext i
  change value (drawCell _ s.2 (if slot i = slot 9 then .blank else cell _)) = _
  by_cases same : i = 9
  · subst i; rw [if_pos rfl,Function.update_self]; rfl
  · rw [if_neg (fun h => same (inj h)), Function.update_of_ne same,Circuit152.drawnCell]
    rfl

theorem carry (C : NNReal) (hr : Respects C) (b : Bool) (n : Fin 4)
    (pref : Complete C hr b (Series150.serial 0 n) (sourceEnd n))
    (start : state (loadedEnd n) = Hidden151.held 0) (r : Nat) :
    Complete C hr b (trial n r) (endAt n r) ∧
      state (endAt n r) = Hidden151.step false (Hidden151.cleared (Prepare150.nextPhase 0 r)) := by
  let s := sourceEnd n
  let m := loadedEnd n
  let z := Monitor152.reached m r
  have mem : m.2.1 = home.2.1 := (Circuit152.outer _ s).2.trans (Trial152.sourceListed n)
  have yes := (Monitor152.pathIff eightWiring scratch m (congrFun mem 0) start r z).mpr
    ⟨rfl,fun j _ t _ => by
      dsimp only [Recognition150.prediction, Trace150.expected]
      rw [Recognition150.identicalPrediction eightWiring (fun _ => Or.inl rfl)]⟩
  have run : Executes step (leg r scratch) s (finish z) :=
    ⟨m,⟨trivial,rfl⟩,(executes_append step _ _ _ _).mpr
      ⟨z,yes,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩⟩
  have cost : charge (leg r scratch) ⊆ keys := by
    change keptFrag _ _ _ load ∪ charge ((Monitor152.schedule _ _ _).append _) ⊆ keys
    rw [charge_append]
    refine Finset.union_subset (Circuit152.cheap _) (Finset.union_subset (Monitor152.scheduleCost ..) ?_)
    exact Finset.union_subset (Circuit152.cheap _) (Finset.union_subset (Circuit152.cheap _) (Finset.empty_subset _))
  have prev := Monitor152.endFields m r
  have listed : (finish z).2.1 = home.2.1 := (Circuit152.outer _ _).2.trans
    ((Circuit152.outer _ z).2.trans (prev.2.trans mem))
  have grid : (finish z).1 = s.1 := (Circuit152.outer _ _).1.trans
    ((Circuit152.outer _ z).1.trans (prev.1.trans (Circuit152.outer _ s).1))
  have met := Series150.keepsTask C hr s (finish z) grid
    (fun i => by rw [listed]; exact Knock132.ownAtSettlement _ i) pref.2.2.1
  refine ⟨Trial152.appendPaid C hr b _ _ s _ pref run cost met,?_⟩
  change state (act (pulse false) (act resetGate z)) = _
  rw [Circuit152.physicalUpdate,resetState,show state z = _ from Monitor152.atRound m start r]
  rfl

/-- The old whole-wiring obstruction uses off-held states. These two particular
controls are reached by actual native words from one common prepared receiver. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧ ∃ n : Fin 4,
      Complete C hr b (trial n 0) (endAt n 0) ∧ Complete C hr b (trial n 2) (endAt n 2) ∧
      countHigh (endAt n 0) = 5 ∧ countHigh (endAt n 2) = 6 ∧
      ¬ InClass C gTwo (launch b) ⟨gTwo,(trial n 0).append (Tap150.test (slot 8))⟩ ∧
      Complete C hr b ((trial n 2).append (Tap150.test (slot 8))) (endAt n 2) := by
  obtain ⟨orig,n,pref,start,_⟩ := Trial152.named C hc hr b
  obtain ⟨c0,a0⟩ := carry C hr b n pref start 0
  obtain ⟨c2,a2⟩ := carry C hr b n pref start 2
  have lo : state (endAt n 0) 8 = false := by rw [a0]; decide +kernel
  have hi : state (endAt n 2) 8 = true := by rw [a2]; decide +kernel
  refine ⟨orig,n,c0,c2,?_,?_,?_,?_⟩
  · unfold countHigh; rw [a0]; decide +kernel
  · unfold countHigh; rw [a2]; decide +kernel
  · rintro ⟨⟨t,h⟩,_⟩
    obtain ⟨v,first,last⟩ := (executes_append step _ _ _ _).mp h
    have e := Trial150.sameEnd first c0.1
    have bad := ((Tap150.runIff _ _ _).mp (e ▸ last)).1
    exact Bool.noConfusion (lo.symm.trans bad)
  · exact Result150.appendIdentityRead C hr b _ _ _ c2
      ((Tap150.runIff _ _ _).mpr ⟨hi,rfl⟩) (Tap150.cost _)

end Seeker.Control152
