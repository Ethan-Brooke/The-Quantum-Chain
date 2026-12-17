/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_the_sign_code_tests_precisely_the_balanced_product
title: The fixed wire computes the two sign bits of the product and the optional guard tests both
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: The fixed wire computes the two sign bits of the product and the optional guard tests both.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Definitions.Def_APFSeeker_TheJointSignCodeAndFourCheckedOffers

set_option autoImplicit false

namespace Seeker.Keep233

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
open Seeker.Self232

open APFMark.Inside (signZ)

theorem injective : Function.Injective decode := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem mux (s : Room) (p a b : Expr) :
    bitAt s (selectE p a b) = if bitAt s p then bitAt s a else bitAt s b := by
  change (!(!bitAt s p || !bitAt s a) || !(bitAt s p || !bitAt s b)) = _
  cases bitAt s p <;> cases bitAt s a <;> cases bitAt s b <;> rfl

theorem tabulate (s : Room) (f : Signs → Bool) :
    bitAt s (table f) = f (code s) := by
  have li (b : Bool) : bitAt s (literal b) = b := by cases b <;> rfl
  simp only [code,table,mux,li]
  cases bitAt s panel.1 <;> cases bitAt s panel.2 <;> rfl

theorem correct (s : Room) : decode (code s) = reading s := by
  unfold reading
  rw [joint,parts,parts]
  let eqb := fun x y : Bool => (!(x || y) || !(!x || !y))
  let a := value (s.2.2 4)
  let b := value (s.2.2 8)
  let c := value (s.2.2 13)
  let d := value (s.2.2 17)
  simp only [code,panel,mux]
  change decode ((if eqb a b then !eqb a c else !eqb a d),
    (if eqb a b then !eqb a d else eqb a c)) =
    productReading (pairM ⟨signZ a,signZ b⟩ ⟨signZ c,signZ d⟩)
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem codes (s t : Room) : code s = code t ↔ reading s = reading t := by
  rw [← correct s,← correct t,injective.eq_iff]

theorem guardIff (s : Room) (u : Signs) : bitAt s (askFor u) = true ↔ code s = u := by
  rcases u with ⟨a,b⟩
  have eq : bitAt s (askFor (a,b)) =
      !((if a then !bitAt s panel.1 else bitAt s panel.1) ||
        (if b then !bitAt s panel.2 else bitAt s panel.2)) := by
    cases a <;> cases b <;> rfl
  rw [eq,code]
  cases a <;> cases b <;> cases bitAt s panel.1 <;> cases bitAt s panel.2 <;> decide

theorem guardRuns (s : Room) (u : Signs) :
    (∃ v, Executes step (checkWord u) s v) ↔ code s = u := by
  constructor
  · rintro ⟨_,y,⟨_,rfl⟩,_,h,_⟩
    exact (guardIff s u).mp h.1
  · intro yes
    let y : Room := (s.1, runWire twoModulators.dims (checkWire u) s.2)
    exact ⟨y,y,⟨trivial,rfl⟩,y,⟨(guardIff s u).mpr yes,rfl⟩,rfl⟩

theorem guardCost (u : Signs) : charge (checkWord u) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (checkWire u))) ∪
    ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
  rw [Finset.union_empty]
  apply Finset.union_subset (Dispatch.wireCost (checkWire u))
  intro v hv
  obtain ⟨i,hi,_⟩ := Finset.mem_map.mp hv
  exact (Finset.notMem_empty i hi).elim

end Seeker.Keep233
