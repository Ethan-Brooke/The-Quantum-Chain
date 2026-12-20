/-
APF Foundation Ledger — private research, Seeker 243
name: APFSeeker_reflection_already_pairs_the_incoming_fields_before_the_focusing_lap
title: Every original three-key offer has the same admission on the two incoming fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Knock132 and Seeker 242.
statement: Every original three-key offer has the same admission on the two incoming fields. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheCommonRawTurnAndTheEarlierFieldControl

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

open APFOne.CornerScalar (field joint num)
open APFPaper6.TwoWaysGrid (swapJ)

theorem priorFlip (i j : Bool) :
    reflect 0 (earlier i j).1.2 = (earlier (!i) j).1.2 := by
  apply (uniquePacket (cross (!i) j).1.2 _).mp
  change LoadedInlet.fly (reflect 0 (packet (cross i j).1.2)) = _
  simp only [LoadedInlet.fly,secondTick]
  change reflect 0 (LoadedInlet.fly (packet (cross i j).1.2)) = _
  rw [deliver,← inputFlip]
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [reflect,field,joint,num,TwoWays.cmul,swapJ,Before117.spin]

theorem oldKeys (C : NNReal) (i j : Bool) {g : Ctx} (w : Word Fr gTwo g)
    (h : charge w ⊆ keys) :
    InClass C gTwo (earlier i j) ⟨g,w⟩ ↔ InClass C gTwo (earlier (!i) j) ⟨g,w⟩ :=
  and_congr (oldOnly w _ _ h rfl rfl (priorFlip i j)) Iff.rfl

theorem fixedService (C : NNReal) (i j : Bool) (p : Word Fr gTwo gTwo)
    {g : Ctx} (v : Word Fr gTwo g)
    (hc : (charge (p.append (Coupling.trial.append v))).card ≤ 3) :
    InClass C gTwo (earlier i j) ⟨g,p.append (Coupling.trial.append v)⟩ ↔
    InClass C gTwo (earlier (!i) j) ⟨g,p.append (Coupling.trial.append v)⟩ := by
  apply oldKeys
  have incl : keys ⊆ charge (p.append (Coupling.trial.append v)) := by
    rw [charge_append,charge_append,Coupling.cost.2.1]
    exact Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  have n : keys.card = 3 := by
    have e := basic
    change (keys.card : NNReal) = 3 at e
    exact_mod_cast e
  exact (Finset.eq_of_subset_of_card_le incl (hc.trans n.ge)).symm.subset

theorem withoutAnswer (C : NNReal) (hc : 1 ≤ C) (i j : Bool) :
    Return.cls C (earlier i j) = Return.cls C (earlier true true) ↔ i = j :=
  (packetClasses C hc i j true true).trans ⟨fun h => h.mpr rfl,fun h => iff_of_true h rfl⟩

end Seeker.Raw243
