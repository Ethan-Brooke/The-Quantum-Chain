/-
APF Foundation Ledger — private research, Seeker 239
name: APFSeeker_the_ordered_companion_is_readable_by_a_native_test_before_and_after_the_response
title: A native test accepts exactly the two held output signs and preserves the grid and ring interiors
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 191, 200 and 221, K4 row 2272, Seeker 238.
statement: A native test accepts exactly the two held output signs and preserves the grid and ring interiors.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_TheOrderedPositiveTestOfEitherHeldCompanion

set_option autoImplicit false

namespace Seeker.Raw239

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
open Seeker.Factor236 APFOccupant.AnyRings
open APFMark.Inside (signZ)
open Seeker.Link237
open APFPaper6.TwoWaysGrid (JField tickSecond)
open Seeker.Dual238
open APFMark.Inside (knockFirstWire knockSecondWire knockFirst knockSecond)

theorem inspectValue (j : Fin 2) (a : Signs) (s : Room) (i : Fin 2) :
    value ((inspected j a s).2.1 i) = true ↔ signAt s j = a := by
  rcases a with ⟨u,v⟩
  have eq : value ((inspected j (u,v) s).2.1 i) =
      !((if u then !(signAt s j).1 else (signAt s j).1) ||
        (if v then !(signAt s j).2 else (signAt s j).2)) := by
    fin_cases j <;> cases u <;> cases v <;> rfl
  rw [eq]
  generalize signAt s j = z
  rcases z with ⟨b,c⟩
  cases u <;> cases v <;> cases b <;> cases c <;> decide

theorem inspectRuns (j : Fin 2) (a : Signs) (s y : Room) :
    Executes step (inspectSign j a) s y ↔
      signAt s j = a ∧ y = inspected j a s := by
  constructor
  · rintro ⟨t,ht,z,hz,h⟩
    have e := ht.2
    subst t
    change z = y at h
    subst y
    exact ⟨(inspectValue j a s 0).mp hz.1,hz.2⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨inspected j a s,⟨trivial,rfl⟩,inspected j a s,
      ⟨(inspectValue j a s 0).mpr ok,rfl⟩,rfl⟩

theorem inspectKeeps (j : Fin 2) (a : Signs) (s : Room) :
    (inspected j a s).1 = s.1 ∧ (inspected j a s).2.2 = s.2.2 ∧
    context89 (inspected j a s).2 = context89 s.2 := by
  have e : (inspected j a s).2.2 = s.2.2 := by
    funext i
    fin_cases i <;> rfl
  refine ⟨rfl,e,?_⟩
  unfold context89 readsCell firstOf secondOf
  rw [e]

theorem inspectCost (j : Fin 2) (a : Signs) : charge (inspectSign j a) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (inspectWire j a))) ∪
    ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  rw [Finset.union_empty]
  apply Finset.union_subset (Dispatch.wireCost (inspectWire j a))
  intro v hv
  obtain ⟨i,hi,_⟩ := Finset.mem_map.mp hv
  exact (Finset.notMem_empty i hi).elim

theorem inspectPaid {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (j : Fin 2) (a : Signs) (ok : signAt s j = a) :
    paid C hr x (w.append (inspectSign j a)) (inspected j a s) := by
  apply appendPaid p _ ((inspectRuns j a s _).mpr ⟨ok,rfl⟩) _ (inspectCost j a)
  have d : drawn (inspected j a s) := fun i => (inspectValue j a s i).mpr ok
  refine ⟨Seeker.Sheet222.taskWith C hr s _ p.2.2.1.1 d,d,?_⟩
  rw [(inspectKeeps j a s).2.2]
  exact p.2.2.1.2.2

theorem inspectIff {C : NNReal} {hr : Respects C} {x s : Room} {w : Word Fr gTwo gTwo}
    (p : paid C hr x w s) (j : Fin 2) (a : Signs) :
    InClass C gTwo x ⟨gTwo,w.append (inspectSign j a)⟩ ↔ signAt s j = a := by
  constructor
  · intro yes
    obtain ⟨y,h⟩ := ((p.2.2.2.2.2 _).mp yes).1
    exact ((inspectRuns j a s y).mp h).1
  · exact fun ok => (inspectPaid p j a ok).2.1

end Seeker.Raw239
