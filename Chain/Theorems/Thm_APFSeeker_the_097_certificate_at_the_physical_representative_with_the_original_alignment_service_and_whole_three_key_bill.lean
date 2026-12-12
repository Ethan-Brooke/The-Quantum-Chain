/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-10; not gated, not reviewed)
name: APFSeeker_the_097_certificate_at_the_physical_representative_with_the_original_alignment_service_and_whole_three_key_bill
title: The 097 certificate read at the physical representative: the selected representative is the actual reached room, served by the original alignment, protocol member and service, at the whole three-key bill, with any later word priced on the full prefix
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Record 159 (way A: 097 meets record 156's exit (i) for the two family ends, as
 conditional statements; the forgetting is chosen, not compelled). Auditor 048 (the compact certificate and carry
 plan, on the author's direction). Seeker 103 and 104. Builder passes 517 and 518. The author to this seat,
 2026-12-10 14:09: "518" (the form to carry).
status: PROVED. The Seeker's construction (Seeker 103), unchanged.
statement: reachedRepresentative, serviceAtRepresentative and fullPrefixAdmission, under 1 <= C and Respects C.
note: The canonical 097 domain is chosen; its packing forgets by choice (W3: Seeker 098, Auditor 043). The off-sector
 default is a mathematical extension, not a physical state. The ends hold of the sector only.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends

set_option autoImplicit false
open APFPaper1.Continuation APFOne APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open APFOne.FirstPairRecord (start)
open Seeker.Contact (Memory)
open Seeker.RingTest (D)
open Seeker.Dispatch (keys)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Five097 (packed97)
open Seeker.HeldEnd097 (sourceFamily97 reading97)
open Seeker.Builder515 (rep97)
open Seeker.Return (satisfies)
open Seeker.Price086 (bill86)

namespace Seeker.PhysicalCarry097

/-- The representative consumed by both family ends is the entire room actually reached. -/
theorem reachedRepresentative (b : Bool) (x y : D) :
    rep97 (sourceFamily97 (HeldEnd097.history97 b x y)) = flatFinish (packed97 x y) := by
  let p := HeldEnd097.history97 b x y
  have hp : p ∈ HeldEnd097.domain97 := ⟨b,x,y,rfl⟩
  obtain ⟨q,hq,hf,eq⟩ := Builder515.rep97_spec (sourceFamily97 p) ⟨p,hp,rfl⟩
  exact eq.trans (HeldEnd097.retainsFinish97 q hq p hp (congrArg reading97 hf))

/-- Include the actual preparation even when appending an arbitrary typed suffix.
    The union uses the physical prefix's original three keys, including reused addresses. -/
theorem fullPrefixAdmission (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (initial : Memory) (x y : D) {h : Ctx} (w : Word Fr gTwo h) :
    InClass C gTwo (start site b initial) ⟨h,(Chain097.history97 x y).append w⟩ ↔
      (∃ z, Executes step w (rep97 (sourceFamily97 (HeldEnd097.history97 b x y))) z) ∧
      calibration gTwo (keys ∪ resource gTwo ⟨h,w⟩) ≤ cap C gTwo := by
  rw [reachedRepresentative]
  obtain ⟨_,_,pre,_,_,keysEq,_⟩ := Chain097.physical97 C hc hr b initial x y
  have cost : charge ((Chain097.history97 x y).append w) = keys ∪ resource gTwo ⟨h,w⟩ :=
    (charge_append _ w).trans (congrArg (fun k => k ∪ charge w) keysEq)
  constructor
  · rintro ⟨⟨z,run⟩,bound⟩
    obtain ⟨t,ranPrefix,tail⟩ := (executes_append step _ _ _ _).1 run
    have eq := (Pair083.reached83 _ ranPrefix).symm.trans (Pair083.reached83 _ pre)
    subst t
    exact ⟨⟨z,tail⟩,by change calibration gTwo (charge _) ≤ cap C gTwo at bound; rwa [cost] at bound⟩
  · rintro ⟨⟨z,tail⟩,bound⟩
    exact ⟨⟨z,(executes_append step _ _ _ _).2 ⟨_,pre,tail⟩⟩,
      by change calibration gTwo (charge _) ≤ cap C gTwo; rwa [cost]⟩

/-- The chosen policy ends in the original protocol word and its full carried-task finish. -/
theorem serviceAtRepresentative (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (initial : Memory) (x y : D) :
    let p := HeldEnd097.history97 b x y
    let finish := rep97 (sourceFamily97 p)
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo (start site b (packed97 x y)) sameWord.val ∧
    Executes step (Chain097.history97 x y) (start site b initial) finish ∧
    InClass C gTwo (start site b initial) ⟨gTwo,Chain097.history97 x y⟩ ∧
    satisfies C hr finish ∧ charge (Chain097.history97 x y) = keys ∧
    ∀ ε, bill86 ε (Chain097.history97 x y) = 3*ε := by
  dsimp only
  rw [reachedRepresentative]
  obtain ⟨_,_,run,ad,task,cost,price⟩ := Chain097.physical97 C hc hr b initial x y
  obtain ⟨_,mem,_,protocol,_,_,_,service,_⟩ := Pair083.occupied83 C hc hr b (packed97 x y)
  exact ⟨mem,protocol,service,run,ad,task,cost,price⟩

end Seeker.PhysicalCarry097
