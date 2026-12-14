/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_series_statements_for_modulator_identification
title: Series in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Series150.lean and its original source and build records.
statement: All twenty updates and their 160 fixed gate checks run after one original service. The price counts the complete union of addresses.
-/
import Definitions.Def_APFSeeker_TheSeriesForModulatorIdentification

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight LawsOfForm

open APFMark.Inside (sideAt twoModulators)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord home launch Complete)

open Seeker.Prepare150 (atPhase nextPhase)

open Seeker.Interface149 (Phase input eight)

open Seeker.Trace150 (cut)

open Seeker.Domain089 (serveThenSettle89 context89)

namespace Seeker.Series150

theorem listed (k : Fin 2) (s : Room) (r : Nat) : (stage k s r).2.1 = s.2.1 := by
  induction r with
  | zero => rfl
  | succ r ih => exact (Trace150.cutListed ..).trans ih

theorem grid (k : Fin 2) (s : Room) (r : Nat) : (stage k s r).1 = s.1 := by
  induction r with
  | zero => rfl
  | succ r ih => exact (Trace150.cutGrid ..).trans ih

theorem phase (k : Fin 2) (s : Room) (p : Phase) (hp : atPhase k s p) (r : Nat) :
    atPhase k (stage k s r) (nextPhase p r) := by
  have stable : ∀ q : Phase, (Identify150.switched q,Trace150.expected q 5) =
      (input (q+1),eight (q+1)) := by decide +kernel
  induction r with
  | zero => exact hp
  | succ r ih => exact (Trace150.cutReading k _ _ ih 5).trans (stable _)

theorem runs (k : Fin 2) (s : Room) (p : Phase) (hp : atPhase k s p) (r : Nat) :
    Executes step (rounds k p r) s (stage k s r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    apply (executes_append step _ _ _ _).2
    exact ⟨_,ih, FusedTrace150.traceRuns k _ _ (phase k s p hp r) 5⟩

theorem cost (k : Fin 2) (p : Phase) (r : Nat) :
    charge (rounds k p r) ⊆ keys := by
  induction r with
  | zero => exact Finset.empty_subset _
  | succ r ih =>
    change charge ((rounds k p r).append _) ⊆ keys
    rw [charge_append]
    exact Finset.union_subset ih (FusedTrace150.traceCost ..)

theorem identification (w : Identify150.Wiring) (k : Fin 2) (s : Room)
    (hp : atPhase k s 0) (h : Fits w k s) :
    (∀ i, Identify150.agreesAtGate (w i) (Identify150.eightWiring i)) ∧
    History149.HasWiringTurn (Identify150.update w) := by
  have numbering : ∀ p : Phase, nextPhase 0 p.val = p := by decide +kernel
  have seen : Identify150.matchesTraces w := by
    intro p t
    funext g
    have arrival := phase k s 0 hp p.val
    rw [numbering] at arrival
    exact (h p t g).trans (Trace150.readsAtCut k _ p arrival (t.val+1) g)
  have eq : Identify150.update w = eightStep := funext fun a => funext fun x =>
    Identify150.actionOnAllInputs w seen a x
  exact ⟨Identify150.identifiable w seen,eq ▸ History149.eightWiring⟩

theorem keepsTask (C : NNReal) (hr : Respects C) (s t : Room) (sameGrid : t.1 = s.1)
    (drawn : ∀ i, value (t.2.1 i) = true) (met : Return.satisfies C hr s) :
    Return.satisfies C hr t := by
  intro d hd
  have known := met d hd
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hd
  change a.val s = true at known
  change a.val t = true
  rcases Finset.mem_insert.mp ha with e | rest
  · subst a
    change t.1.1 _ = true
    rw [sameGrid]
    exact known
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp rest
    change sideAt twoModulators.dims twoModulators.content i t.2 = true
    simp only [sideAt,drawn,Bool.true_or]

/-- All twenty updates and their 160 fixed gate checks run after one original service.
The price counts the complete union of addresses. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2) :
    HeldGrid138.OriginalRun C hr b k ∧ ∃ n : Fin 4, let s := Prepare150.reached k n.val home
      atPhase k s 0 ∧ Complete C hr b (serial k n) (stage k s 4) ∧
      (∀ w : Identify150.Wiring, Fits w k s →
        (∀ i, Identify150.agreesAtGate (w i) (Identify150.eightWiring i)) ∧
        History149.HasWiringTurn (Identify150.update w)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,served,allowed,spent,_,taskS,_,held⟩ := Domain089.namedFirst89 C hc hr b
  obtain ⟨n,hp⟩ := Prepare150.phaseZero k home (held k)
  let s := Prepare150.reached k n.val home
  have run : Executes step (serial k n) (launch b) (stage k s 4) :=
    (executes_append step _ _ _ _).2 ⟨s,(executes_append step _ _ _ _).2
      ⟨_,served,Prepare150.runs k home n.val⟩, runs k s 0 hp 4⟩
  have total : charge (serial k n) = keys := by
    simp only [serial,charge_append,spent,Finset.union_eq_left.mpr (Prepare150.cost k n.val),
      Finset.union_eq_left.mpr (cost k 0 4)]
  have capKeys := allowed.2
  change calibration gTwo (charge serveThenSettle89) ≤ cap C gTwo at capKeys
  rw [spent] at capKeys
  refine ⟨(HeldGrid138.named C hc hr b k).1,n,hp,⟨run,⟨⟨_,run⟩,?_⟩,?_,total,?_,?_⟩,
    fun w h => identification w k s hp h⟩
  · change calibration gTwo (charge _) ≤ cap C gTwo
    rwa [total]
  · apply keepsTask C hr s _ (grid k s 4)
    · intro i
      rw [listed]
      change value ((Prepare150.reached k n.val home).2.1 i) = true
      rw [Prepare150.own]
      exact Knock132.ownAtSettlement .. 
    · exact Prepare150.task C hr k n.val home (Knock132.ownAtSettlement _) taskS
  · intro ε
    change ε * calibration gTwo (charge _) = 3 * ε
    rw [total,ServingMotion.exact_bill APFOne.TicksBeforePair.site,mul_comm]
  · intro t u
    rw [Close124.fitsAfter C _ run,total]

end Seeker.Series150
