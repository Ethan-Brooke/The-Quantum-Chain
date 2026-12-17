/-
APF Foundation Ledger — private research, Seeker 236
name: APFSeeker_any_boolean_question_on_the_stored_code_has_a_native_positive_offer_at_the_original_price
title: Any Boolean question of the recorded sign has an actual positive offer without another key
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 235.
statement: Any Boolean question of the recorded sign has an actual positive offer without another key.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_OneContinuationForEachRemainingSignAfterAnyFirstPair

set_option autoImplicit false

namespace Seeker.Factor236

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235

theorem getAnswer (f : Signs → Bool) (t : Room) (j : Fin 2) :
    value ((answered f t).2.1 j) = f (code t) := tabulate t f

theorem askRuns (f : Signs → Bool) (s t : Room) :
    Executes step (ask f) s t ↔ f (code s) = true ∧ t = answered f s := by
  constructor
  · rintro ⟨y,hy,z,hz,h⟩
    have e := hy.2
    subst y
    change z = t at h
    subst t
    exact ⟨(getAnswer f s 0).symm.trans hz.1,hz.2⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨answered f s,⟨trivial,rfl⟩,answered f s,
      ⟨(getAnswer f s 0).trans ok,rfl⟩,rfl⟩

theorem askCost (f : Signs → Bool) : charge (ask f) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (offerWire f))) ∪
    ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  rw [Finset.union_empty]
  apply Finset.union_subset (Dispatch.wireCost (offerWire f))
  intro v hv
  obtain ⟨i,hi,_⟩ := Finset.mem_map.mp hv
  exact (Finset.notMem_empty i hi).elim

theorem sameRings (f : Signs → Bool) (s : Room) :
    context89 (answered f s).2 = context89 s.2 := by
  have e : (answered f s).2.2 = s.2.2 := by
    funext i
    fin_cases i <;> rfl
  unfold context89 readsCell firstOf secondOf
  rw [e]

theorem askPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (f : Signs → Bool) (yes : f (code s) = true) :
    paid C hr x (w.append (ask f)) (answered f s) := by
  apply appendPaid p _ ((askRuns f s _).mpr ⟨yes,rfl⟩) _ (askCost f)
  have d : drawn (answered f s) := fun i => (getAnswer f s i).trans yes
  refine ⟨Seeker.Sheet222.taskWith C hr s _ p.2.2.1.1 d,d,?_⟩
  rw [sameRings]
  exact p.2.2.1.2.2

theorem askIff {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (f : Signs → Bool) :
    (InClass C gTwo x ⟨gTwo,w.append (ask f)⟩ ↔ f (code s) = true) ∧
    charge (w.append (ask f)) = keys := by
  refine ⟨⟨?_,fun y => (askPaid p f y).2.1⟩,?_⟩
  · intro yes
    obtain ⟨⟨t,e⟩,_⟩ := (p.2.2.2.2.2 (ask f)).mp yes
    exact ((askRuns f s t).mp e).1
  · rw [charge_append,p.2.2.2.1,Finset.union_eq_left.mpr (askCost f)]

end Seeker.Factor236
