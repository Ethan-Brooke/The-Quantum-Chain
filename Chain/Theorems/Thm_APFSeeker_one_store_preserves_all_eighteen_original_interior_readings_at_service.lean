/-
APF Foundation Ledger — theorem candidate, 2026-12-10
name: APFSeeker_one_store_preserves_all_eighteen_original_interior_readings_at_service
title: The eighteen original interior forms remain present and readable after the full original service
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 325, item five. Paper 1 Supplement v9.28, original occupancy and complete resource account. Seeker 098 in the original two-ring world.
statement: An admitted native store and service keep the entire buffer. Each subsequent cell read retains the whole task and the three-key price on success.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheRetainedInteriorAndRepeatedService
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.OccupiedFlight APFMark.Inside LawsOfForm
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (flatFinish flatWrite sameWord)
open Seeker.Families090 (cellTest90)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)
namespace Seeker.Memory098

private theorem draws (s : Memory) (f : Form) : drawCell twoModulators.dims s (embed f) = f := by
  induction f with
  | blank => rfl
  | cross f ih => exact congrArg Form.cross ih
  | beside a b ia ib => exact congrArg₂ Form.beside ia ib

theorem writes98 (v : Interior98) (s : Room) :
    Executes step (store98 v) s (s.1,memory98 v) ∧ charge (store98 v) ⊆ keys := by
  have interior : runWire twoModulators.dims (storeWire98 v) s.2 = memory98 v :=
    Prod.ext rfl (funext (fun j => draws s.2 (v j)))
  constructor
  · exact ⟨(s.1,memory98 v), ⟨trivial, Prod.ext rfl interior.symm⟩, rfl⟩
  · change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (storeWire98 v))) ∪ ∅ ⊆ keys
    simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost (storeWire98 v)

theorem retained98 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool)
    (initial : Memory) (v : Interior98) :
    let s := start site side initial
    let m := memory98 v
    let w := storeServe98 v
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo (start site side m) sameWord.val ∧
    Executes step w s (flatFinish m) ∧ InClass C gTwo s ⟨gTwo,w⟩ ∧
    satisfies C hr (flatFinish m) ∧ charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    (flatWrite m).2.2 = v ∧ (flatFinish m).2.2 = v := by
  intro s m w
  obtain ⟨draw,price⟩ := writes98 v s
  obtain ⟨owner, member, allowed, _, _, run, admits, full, keysEq, bill⟩ :=
    Seeker.Service097.serves97 C hc hr side initial m (store98 v) draw price
  exact ⟨owner,member,allowed,run,admits,full,keysEq,bill,rfl,funext (Seeker.Service097.off97 m)⟩

theorem readsBuffer98 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool)
    (initial : Memory) (v : Interior98) (j : Fin 18) :
    let w := (storeServe98 v).append (cellTest90 j)
    charge w = keys ∧ (∀ ε, bill86 ε w = 3*ε) ∧
    (InClass C gTwo (start site side initial) ⟨gTwo,w⟩ ↔ value (v j) = true) ∧
    (value (v j) = true → ∃ z, Executes step w (start site side initial) z ∧ satisfies C hr z) := by
  obtain ⟨_,_,_,run,_,full,price,_⟩ := retained98 C hc hr side initial v
  exact Seeker.Service097.checked97 C hc hr _ _ _ j run price full

theorem allBits98 (C : NNReal) (bs cs : Fin 18 → Bool) :
    InClass C gTwo (flatFinish (memory98 (boolStore98 bs))) =
    InClass C gTwo (flatFinish (memory98 (boolStore98 cs))) ↔ bs = cs := by
  constructor
  · intro eq
    funext j
    have e := (congrFun eq ⟨gTwo,cellTest90 j⟩).to_iff
    rw [Seeker.Service097.reads97,Seeker.Service097.reads97] at e
    have h (b : Bool) : value (normal b) = b := by cases b <;> rfl
    exact Bool.eq_iff_iff.mpr ((h (bs j)) ▸ (h (cs j)) ▸
      (show value (normal (bs j)) = true ↔ value (normal (cs j)) = true from e))
  · rintro rfl
    rfl

end Seeker.Memory098
