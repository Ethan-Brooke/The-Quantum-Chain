/-
APF Foundation Ledger — private research, Seeker 231
name: APFSeeker_a_single_native_offer_checks_every_entry_and_keeps_the_two_interiors
title: The native positive comparison succeeds exactly on the proposed raw array and preserves both interiors
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 565, JointSheets, Seeker 132, 222 and 230A.
statement: The native positive comparison succeeds exactly on the proposed raw array and preserves both interiors.
note: Private research. Supplied receiver where applicable. No general selection of the physical reading or count change.
-/
import Definitions.Def_APFSeeker_TwoExactChecksOfTheFourHeldProductsAroundTheTwoNativeKnocks

set_option autoImplicit false

namespace Seeker.Test231

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOccupant.AnyRings APFOccupant.RingWords
open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Price086 (bill86)

open APFSib.JointSheets Seeker.Knock132

open Seeker.Sheet222

open APFMark.Inside (drawCell signZ)

theorem allTrue (m : Memory) (a b : Expr) :
    value (drawCell twoModulators.dims m (allOf a b)) = true ↔
      value (drawCell twoModulators.dims m a) = true ∧
      value (drawCell twoModulators.dims m b) = true := by
  change (!(! (value (drawCell twoModulators.dims m a)) ||
    ! (value (drawCell twoModulators.dims m b)))) = true ↔ _
  cases value (drawCell twoModulators.dims m a) <;>
    cases value (drawCell twoModulators.dims m b) <;> decide

theorem entryTrue (m : Memory) (v : ℤ) (a b : Expr) :
    value (drawCell twoModulators.dims m (entry v a b)) = true ↔
      v = signZ (value (drawCell twoModulators.dims m a)) *
        signZ (value (drawCell twoModulators.dims m b)) := by
  let x := value (drawCell twoModulators.dims m a)
  let y := value (drawCell twoModulators.dims m b)
  have ev : value (drawCell twoModulators.dims m (eqSign a b)) =
      (!(x || y) || !(!x || !y)) := rfl
  change _ ↔ v = signZ x * signZ y
  unfold entry
  split
  · subst v
    rw [ev]
    cases x <;> cases y <;> decide
  split
  · subst v
    change (!value (drawCell twoModulators.dims m (eqSign a b))) = true ↔ _
    rw [ev]
    cases x <;> cases y <;> decide
  · change false = true ↔ _
    cases x <;> cases y <;> simp [signZ] <;> omega

theorem answerExact (A : JointM) (s : Room) (i : Fin 2) :
    value ((checked A s).2.1 i) = true ↔ A = joint s.2 := by
  change value (drawCell twoModulators.dims s.2 (offer A)) = true ↔ _
  rw [joint,parts,parts]
  simp only [offer,allTrue,entryTrue]
  constructor
  · rintro ⟨⟨a,b⟩,c,d⟩
    ext j k
    fin_cases j <;> fin_cases k
    · exact a
    · exact b
    · exact c
    · exact d
  · intro e
    subst A
    exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem interiors (A : JointM) (s : Room) :
    (checked A s).1 = s.1 ∧ (checked A s).2.2 = s.2.2 ∧
    context89 (checked A s).2 = context89 s.2 ∧ joint (checked A s).2 = joint s.2 := by
  have inner : (checked A s).2.2 = s.2.2 := by
    funext j
    fin_cases j <;> rfl
  have ctx : context89 (checked A s).2 = context89 s.2 := by
    unfold context89 readsCell firstOf secondOf
    rw [inner]
  refine ⟨rfl,inner,ctx,?_⟩
  simp only [joint,parts,ctx]

theorem offerIff (A : JointM) (s v : Room) :
    Executes step (testWord A) s v ↔ A = joint s.2 ∧ v = checked A s := by
  constructor
  · rintro ⟨y,hy,z,hz,h⟩
    have e := hy.2
    subst y
    have g := hz.1
    change z = v at h
    subst v
    exact ⟨(answerExact A s 0).mp g,hz.2⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨checked A s,⟨trivial,rfl⟩,checked A s,⟨(answerExact A s 0).mpr ok,rfl⟩,rfl⟩

theorem testCost (A : JointM) : charge (testWord A) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0)
    (.wire twoModulators (testWire A))) ∪
    ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  rw [Finset.union_empty]
  apply Finset.union_subset (Dispatch.wireCost (testWire A))
  intro v hv
  obtain ⟨i,hi,_⟩ := Finset.mem_map.mp hv
  exact (Finset.notMem_empty i hi).elim

end Seeker.Test231
