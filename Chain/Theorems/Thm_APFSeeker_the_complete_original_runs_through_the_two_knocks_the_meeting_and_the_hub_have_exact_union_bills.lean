/-
APF Foundation Ledger — private research, Seeker 207
name: APFSeeker_the_complete_original_runs_through_the_two_knocks_the_meeting_and_the_hub_have_exact_union_bills
title: Full union prices for the scheduled original service the inserted common knock the two way return and the optional positive test
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 205 and 206, Builder pass 760 and record 123.
statement: Full union prices for the scheduled original service the inserted common knock the two way return and the optional positive test. The physical application uses the supplied original receiver only. The matrix conditions are explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_common_midpoint_word_executes_with_either_held_setting_and_keeps_all_three_full_tasks

set_option autoImplicit false

namespace Seeker.Mass207

open APFOne APFPaper1.Continuation APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Interface149 (eight)
open Seeker.Time185 Seeker.Frame194
open APFPaper6.TurnRule3 (Num4)
open APFSib.TwoModulators (halfTurnRenaming)
open Seeker.Mass206 Seeker.Clock200 Seeker.Flanks201 Seeker.Shared202 Seeker.Fixed204
open Seeker.Joint205
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madePairF gainPair)
open APFPaper6.TurnRule3 (V3)
open Seeker.Kept198 (word applyWire W runsWire)
open Seeker.Knock132 (after nativeWord)
open LawsOfForm
open APFOne.DiracWalk Matrix
open scoped ComplexConjugate

theorem account (C : NNReal) (s : Bool) (w : LocalWord) (x : Room)
    (K : Finset (Rec gTwo)) (n : ℕ) (g : Executes step w (launch s) x)
    (e : charge w = K) (p : calibration gTwo K = (n : NNReal)) : charged C s w x K n := by
  refine ⟨g,e,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge w) = _
    rw [e,p,mul_comm]
  · change ((∃ y, Executes step w (launch s) y) ∧ calibration gTwo (charge w) ≤ _) ↔ _
    rw [e,p,and_iff_right ⟨_,g⟩]
  · intro k v
    simpa only [e] using Close124.fitsAfter C _ g v

theorem samePrice (a : Pair) (b : Option Bool) :
    charge (stage a b) = sevenKeys ∧ charge (flight a b) = throughKeys ∧
    charge (tested a b) = detectedKeys := by
  have le : keys ⊆ sevenKeys :=
    Finset.Subset.trans (Finset.subset_insert _ _) (Finset.Subset.trans (Finset.subset_insert _ _)
      (Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _)))
  have x : charge (stage a b) = charge (Fixed204.whole b) := by
    rw [stage,charge_append,allCost,Finset.union_eq_left.mpr (Finset.Subset.trans (inside a) le)]
  have y : charge (flight a b) = charge (collect b) := by
    rw [flight,collect,charge_append,charge_append,x]
  exact ⟨x.trans (allCost b),y.trans (throughCost b).1,by
    rw [tested,charge_append,y,← charge_append]
    exact (probeCost b).1⟩

theorem allBills (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool)
    (a : Pair) (b : Option Bool) :
    HeldGrid138.OriginalRun C hr s 0 ∧ Complete C hr s Coupling.trial s0 ∧
    charged C s (Fixed204.whole b) (arrival b) sevenKeys 7 ∧
    charged C s (stage a b) (struck a (arrival b)) sevenKeys 7 ∧
    charged C s (flight a b) (struck a (finishAt (near b))) throughKeys 8 ∧
    ((∃ y, Executes step (tested a b) (launch s) y) ↔ b = none) ∧
    (b = none → charged C s (tested a b) (struck a registered) detectedKeys 9) := by
  obtain ⟨origin,c,_⟩ := exactOriginal C hc hr s
  have x := arrivalRun b c.1
  have y : Executes step (stage a b) (launch s) (struck a (arrival b)) :=
    (executes_append step _ _ _ _).mpr ⟨_,x,(intervenes a _).2.2.2.1⟩
  have z : Executes step (flight a b) (launch s) (struck a (finishAt (near b))) :=
    (executes_append step _ _ _ _).mpr ⟨_,y,gather a b⟩
  obtain ⟨u,v,t⟩ := samePrice a b
  have pos (h : b = none) : charged C s (tested a b) (struck a registered) detectedKeys 9 := by
    subst b
    exact account C s _ _ _ _ ((executes_append step _ _ _ _).mpr ⟨_,z,sense a⟩) t
      (by simpa using (probeCost none).2)
  refine ⟨origin,c,account C s _ _ _ _ x (allCost b) (by simpa using counts.1),
    account C s _ _ _ _ y u (by simpa using counts.1),
    account C s _ _ _ _ z v (by simpa using (throughCost b).2),?_,pos⟩
  constructor
  · rintro ⟨r,e⟩
    obtain ⟨m,j,h⟩ := (executes_append step (flight a b) detect _ _).mp e
    have eq := (Pair083.reached83 _ j).symm.trans (Pair083.reached83 _ z)
    subst m
    exact (response a b).mp ⟨r,h⟩
  · exact fun h => ⟨_,(pos h).1⟩

end Seeker.Mass207
