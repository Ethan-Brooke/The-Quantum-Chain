/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_the_earlier_corner_test_and_the_exact_price_of_distinguishing_the_two_services
title: The earlier corner equality predicts the class and a fourth key is necessary and sufficient for a distinguishing continuation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: The earlier corner equality predicts the class and a fourth key is necessary and sufficient for a distinguishing continuation. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_common_prewrite_knock_serves_both_inputs_at_three_keys_without_selecting_the_match
import Theorems.Thm_APFSeeker_two_opposite_earlier_corners_determine_the_match_without_the_writer

set_option autoImplicit false

namespace Seeker.Raw243

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242

theorem prediction (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (i j : Bool) :
    let F := (earlier i j).1.2
    let a := (F site ⟨-1,-1,-1⟩).2
    let b := (F site ⟨1,1,1⟩).1
    ((a.r,a.x) = (b.r,b.x) ∧ (b.r,b.x) ≠ (0,0)) ↔
      Return.cls C (written (focused i j)) = (alignTwo C hr site).carrier :=
  (atSource i j).trans (service C hc hr i j).2.2.2.symm

theorem tailAt (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Fin 2) (i j : Bool)
    {g : Ctx} (v : Word Fr gTwo g) :
    InClass C gTwo (earlier i j) ⟨g,(whole k).append v⟩ ↔
    InClass C gTwo (cross i j) ⟨g,Coupling.trial.append v⟩ := by
  obtain ⟨e,c⟩ := leadRun C k i j
  have a : history C hr (earlier i j) (whole k) (ready (focused i j)) keys 3 :=
    (includingPrefix C hc hr i j (lead k) e c).2
  have b := (service C hc hr i j).2.1
  have eq : Return.cls C (focused i j) = Return.cls C (cross i j) := (focus C (cross i j)).2.2
  exact (a.2.2.2.2.2 v).trans ((b.2.2.2.2.2 v).symm.trans (sameAt C eq _))

theorem priceBoundary (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Fin 2) (i : Bool) :
    (∀ {g : Ctx} (v : Word Fr gTwo g),
      InClass C gTwo (earlier i i) ⟨g,(whole k).append v⟩ ↔
      InClass C gTwo (earlier i (!i)) ⟨g,(whole k).append v⟩) ↔ cap C gTwo < 4 := by
  have p := sharp C hc hr i
  rw [← originalFactor] at p
  refine Iff.trans ?_ p
  constructor <;> intro h g v <;>
    first
    | exact (tailAt C hc hr k i i v).symm.trans ((h v).trans (tailAt C hc hr k i (!i) v))
    | exact (tailAt C hc hr k i i v).trans ((h v).trans (tailAt C hc hr k i (!i) v).symm)

theorem separatingOffer (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (k : Fin 2) (i j : Bool) :
    let v := (hops.append probe).append close
    charge ((whole k).append v) = fourKeys ∧ calibration gTwo fourKeys = 4 ∧
    (InClass C gTwo (earlier i j) ⟨gTwo,(whole k).append v⟩ ↔ i ≠ j ∧ 4 ≤ cap C gTwo) := by
  intro v
  have he : Coupling.trial.append v = readout := by
    simp only [readout,launch,v,Word.append_assoc]
  have paid := (leadRun C k i j).2
  have sub : charge (lead k) ⊆ fourKeys := Finset.Subset.trans paid (Finset.subset_insert _ _)
  refine ⟨?_,probeCharge.2,?_⟩
  · rw [whole,Word.append_assoc,he,charge_append,probeCharge.1,Finset.union_eq_right.mpr sub]
  · rw [tailAt C hc hr k i j v,he,singleGate C hc hr]

end Seeker.Raw243
