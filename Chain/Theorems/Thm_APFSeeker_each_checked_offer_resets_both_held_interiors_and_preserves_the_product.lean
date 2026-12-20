/-
APF Foundation Ledger — private research, Seeker 233
name: APFSeeker_each_checked_offer_resets_both_held_interiors_and_preserves_the_product
title: The fixed product memory and the guarded literal replacement have the same held signs and the correct product
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1, 2 and 5 Supplements, Sib 569, K4 row 2272 and Seeker 232.
statement: The fixed product memory and the guarded literal replacement have the same held signs and the correct product.
note: Supplied receiver and separate algebra. No adoption of a physical copy identification or new premise.
-/
import Theorems.Thm_APFSeeker_the_sign_code_tests_precisely_the_balanced_product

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

open APFOccupant.HeldRing (H1 H2 H3 H4 held_iff)

theorem forms (k : Option Signs) (s : Room) :
    drawn (stored k s) ∧
    ∀ i, value ((stored k s).2.2 i) = cell (k.getD (code s)) i := by
  cases k with
  | none => exact ⟨fun _ => rfl,fun j => tabulate s (fun u => cell u j)⟩
  | some u =>
    refine ⟨fun _ => rfl,?_⟩
    intro j
    change bitAt s (literal (cell u j)) = cell u j
    cases cell u j <;> rfl

theorem layout (z : Room) (u : Signs) (h : ∀ i, value (z.2.2 i) = cell u i) :
    context89 z.2 0 = H3 ∧ context89 z.2 1 = stencil u := by
  have a (i : Fin 9) : value ((firstOf z.2).2 i) = Fin.cases H3.1 H3.2 i := by
    change value (z.2.2 ⟨i.val,_⟩) = _
    rw [h]
    fin_cases i <;> rfl
  have b (i : Fin 9) :
      value ((secondOf z.2).2 i) = Fin.cases (stencil u).1 (stencil u).2 i := by
    change value (z.2.2 ⟨i.val+9,_⟩) = _
    rw [h]
    fin_cases i <;> rfl
  refine ⟨Prod.ext (a 0) (funext fun j => ?_), Prod.ext (b 0) (funext fun j => ?_)⟩
  · exact a j.succ
  · exact b j.succ

theorem content (z : Room) (u : Signs) (h : ∀ i, value (z.2.2 i) = cell u i) :
    (∀ j, held (context89 z.2 j)) ∧ reading z = decode u := by
  obtain ⟨a,b⟩ := layout z u h
  constructor
  · intro j
    rw [held_iff]
    fin_cases j
    · exact Or.inr (Or.inr (Or.inl a))
    · change context89 z.2 1 = H1 ∨ context89 z.2 1 = H2 ∨
        context89 z.2 1 = H3 ∨ context89 z.2 1 = H4
      rw [b]
      rcases u with ⟨p,q⟩
      cases p <;> cases q <;> simp [stencil]
  · rw [reading,joint,parts,parts,a,b]
    rcases u with ⟨p,q⟩
    cases p <;> cases q <;> decide

theorem constant (u : Signs) (s t : Room) (g : s.1 = t.1) :
    stored (some u) s = stored (some u) t := by
  refine Prod.ext g (Prod.ext rfl (funext fun j => ?_))
  change APFMark.Inside.drawCell _ s.2 (literal (cell u j)) =
    APFMark.Inside.drawCell _ t.2 (literal (cell u j))
  cases cell u j <;> rfl

theorem storeCost (k : Option Signs) : charge (storeWord k) ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (storeWire k))) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]
  exact Dispatch.wireCost _

theorem checked (s : Room) (u : Signs) :
    Executes step (offer u) s (stored (some u) s) ↔ code s = u := by
  rw [offer,executes_append]
  constructor
  · rintro ⟨y,e,_⟩
    exact (guardRuns s u).mp ⟨y,e⟩
  · intro h
    let y : Room := (s.1, runWire twoModulators.dims (checkWire u) s.2)
    refine ⟨y,⟨y,⟨trivial,rfl⟩,y,⟨(guardIff s u).mpr h,rfl⟩,rfl⟩,?_⟩
    rw [constant u s y rfl]
    exact ⟨stored (some u) y,⟨trivial,rfl⟩,rfl⟩

end Seeker.Keep233
