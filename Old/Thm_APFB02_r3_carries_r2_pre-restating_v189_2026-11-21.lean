/-
APF Foundation Ledger — theorem node DRAFT, PROPOSED (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not
 reviewed, not released)
name: APFB02_r3_carries_r2
title: The proposed form of B02 with its list complete implies the published form, is the published form together with "told apart", equivalently together with completeness of the list, and makes the physical objects of a context the combinations of sides of its distinctions
inputs_revision: 2026-11-14.1
proposed_for_inputs_revision: 2026-11-14.2 (NOT INSTALLED)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: FOUNDATION_INPUTS.json revision 2026-11-14.1, B02 (wording unchanged by the proposal) and B01. The two
 proposed forms Def_APF_B02_DeclaredInput_r3_whole_proposed and Def_APF_B02_DeclaredInput_r3_proposed. The
 published form Def_APF_B02_DeclaredInput_r2_whole_proposed (node f9a6d749-0b2d-4546-ab2f-a077784e6839).
 Thm_APFB02_told_apart_from_the_definition (pass 53). The author's direction of 2026-11-14 17:52 HST
 ("Proceed") to prepare the fix as a proposal.
consumes_inputs: none as hypotheses in the first four theorems (they compare forms). In the last two, B02's
 first clause (hresp), its second sentence (hcube) and completeness (htold), or the proposed form whole.
statement: (r2_whole_of_r3_whole) the proposed form implies the published form, so every theorem proved from
 the published form holds from the proposed one. (r3_whole_iff_r2_whole_and_told_apart) the proposed form
 is exactly the published form together with "told apart" in every context. (r3_whole_iff_r3) the
 Init-only form and the finite-set form are equivalent. (r3_iff_r2_and_complete) the proposed form is the
 form of revision 2026-11-14.1 together with completeness of the list in every context.
 (objects_are_the_alignments) where finitely many distinctions each read states of one profile alike,
 every combination of sides is held, and the list is complete, the physical objects correspond one to one
 with the combinations of sides. (objects_are_the_alignments_of_r3) that holds in every context of the
 proposed form with a finite list.
reading: the fix adds no sentence and loses nothing published. Its one new consequence, with the second
 sentence, is that a context's physical objects are exactly the alignments of its listed distinctions.
not_claimed: that the proposal is, or should be, the declared form (only the author edits the inputs); that
 a context's list is finite; anything about which objects are actual.
-/
import Definitions.Def_APF_B02_DeclaredInput_r3_whole_proposed
import Definitions.Def_APF_B02_DeclaredInput_r3_proposed
import Definitions.Def_APF_B01_DeclaredInput
import Theorems.Thm_APFB02_r2_carries_first_sentence
import Theorems.Thm_APFB02_r2_list_form
import Theorems.Thm_APFB02_told_apart_from_the_definition

set_option autoImplicit false

namespace APFB02

theorem r2_whole_of_r3_whole {Context : Type*} {X Q P Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop)
    (h : B02SourceMeaning_r3_whole Cont Delta maintained sufficient usesToRealize) :
    B02SourceMeaning_r2_whole Cont Delta maintained sufficient usesToRealize :=
  h.1

theorem r3_whole_iff_r2_whole_and_told_apart {Context : Type*} {X Q P Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop) :
    B02SourceMeaning_r3_whole Cont Delta maintained sufficient usesToRealize ↔
      (B02SourceMeaning_r2_whole Cont Delta maintained sufficient usesToRealize ∧
        ∀ g : Context,
          ToldApart (Cont g) (fun (d : {f : X g → Bool // Delta g f}) (x : X g) => d.val x)) :=
  ⟨fun h => ⟨h.1, fun g x y hxy => h.2 g x y hxy⟩, fun h => ⟨h.1, fun g x y hxy => h.2 g x y hxy⟩⟩

theorem r3_whole_iff_r3 {Context : Type*} {X Q P Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop) :
    B02SourceMeaning_r3_whole Cont Delta maintained sufficient usesToRealize ↔
      B02SourceMeaning_r3 Cont Delta maintained sufficient usesToRealize := by
  have e : B02SourceMeaning_r2_whole Cont Delta maintained sufficient usesToRealize ↔
      B02SourceMeaning_r2 Cont Delta maintained sufficient usesToRealize :=
    (r2_whole_iff_r2_init Cont Delta maintained sufficient usesToRealize).trans
      (r2_iff_r2_init Cont Delta maintained sufficient usesToRealize).symm
  constructor
  · intro h
    exact ⟨e.mp h.1, fun g x y hxy => h.2 g x y hxy⟩
  · intro h
    exact ⟨e.mpr h.1, fun g x y hxy => h.2 g x y hxy⟩

theorem r3_iff_r2_and_complete {Context : Type*} {X Q P Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop) :
    B02SourceMeaning_r3 Cont Delta maintained sufficient usesToRealize ↔
      (B02SourceMeaning_r2 Cont Delta maintained sufficient usesToRealize ∧
        ∀ g : Context,
          DomainComplete (Cont g)
            (fun (d : {f : X g → Bool // Delta g f}) (x : X g) => d.val x)) :=
  ⟨fun h => ⟨h.1, fun g => (toldApart_iff_domainComplete _ _).mp (h.2 g)⟩,
    fun h => ⟨h.1, fun g => (toldApart_iff_domainComplete _ _).mpr (h.2 g)⟩⟩

theorem objects_are_the_alignments {X Q D : Type*} [Fintype D] (Cont : X → Q → Prop)
    (reads : D → X → Bool)
    (hresp : ∀ (d : D) (x y : X), Cont x = Cont y → reads d x = reads d y)
    (hcube : EveryCombinationHeld reads) (htold : ToldApart Cont reads) :
    Function.Bijective
      (fun (s : APFB01.PhysicalState Cont) (d : D) => Quot.lift (reads d) (hresp d) s) := by
  constructor
  · intro s t hst
    exact physical_objects_told_apart Cont reads hresp htold s t (fun d => congrFun hst d)
  · intro v
    obtain ⟨x, hx⟩ := hcube Finset.univ v
    exact ⟨APFB01.physicalClass Cont x, funext (fun d => hx d (Finset.mem_univ d))⟩

theorem objects_are_the_alignments_of_r3 {Context : Type*} {X Q P Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop)
    (h : B02SourceMeaning_r3 Cont Delta maintained sufficient usesToRealize)
    (g : Context) [Fintype {f : X g → Bool // Delta g f}] :
    Function.Bijective
      (fun (s : APFB01.PhysicalState (Cont g)) (d : {f : X g → Bool // Delta g f}) =>
        Quot.lift (fun x : X g => d.val x) (fun x y hxy => (h.1.1 g d).1 x y hxy) s) :=
  objects_are_the_alignments (Cont g)
    (fun (d : {f : X g → Bool // Delta g f}) (x : X g) => d.val x)
    (fun d x y hxy => (h.1.1 g d).1 x y hxy) (h.1.2 g) (h.2 g)

end APFB02
