/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper10_Paper_10s_held_quotients_carried_into_the_tree_the_observed_equivalence_the_factorization_through_the_quotient_completeness_and_two_boundaries
title: Paper 10's held quotients, carried into the tree: the observed equivalence, the factorization through the
 quotient, completeness, and two boundaries
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 14:32 Pacific: "Lets reveiw todays progress on k3 and
 the larger quantum route. where does our work fit, and can we start adding it to the tree?". A direction; not a
 ruling. Carried from Paper 10's Lean, copied from the author's computer at __APF Library/Prove2Me/Paper10 on
 2026-12-04 and built unchanged beside the tree by this seat's pass 356 (NOTE of pass 356).
 Paper 10's file Paper10/HeldQuotientsProofs.lean (sha256
 1ca6ae2c9f728f11b136694cf779ecd8cc906f63604e13c866e9f0cc5418c8e5). Its definitions are in
 Def_APFPaper10_HeldQuotientsOfPaper10WithItsFactorMapMadePublic.
status: PROVED, as in Paper 10. Carried with this header added, its import pointed at the definitions file above,
 the private def `factor` moved there, and the private lemma `factor_injective` made a theorem. Every proof is
 Paper 10's, unchanged.
statement: in words, Paper 10's. (factor_injective) where the encoding is complete, the factor map is one to one.
 (observed_equivalence) two states are alike exactly when every test reads them alike. (quotient_complete)
 the projection is complete. (quotient_factorization) a map that respects the setoid goes through the quotient
 in exactly one way. (complete_image_equivalence) a complete encoding's image is the quotient.
 (record_distinction_loss) a record that merges two states some test tells apart cannot give back the quotient.
 (partial_readout_boundary) with a gap, common agreement is not passed on, and agreement is not equivalence.
 (first_order_descent_boundary) the whole relation on two values does not let the identity through.
 (complete_carrier_unique_embedding) a complete encoding gives one embedding of the quotient onto its image.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper10_HeldQuotientsOfPaper10WithItsFactorMapMadePublic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFPaper10.HeldQuotients

theorem factor_injective {X L : Type*} (s : Setoid X) (encode : X → L)
    (h : Complete s encode) : Function.Injective (factor s encode (fun x y => (h x y).mpr)) := by
  intro a b
  induction a using Quotient.inductionOn with | h x =>
    induction b using Quotient.inductionOn with | h y =>
      intro hxy
      exact Quotient.sound ((h x y).mp hxy)

theorem observed_equivalence {X T R : Type*} (observe : X → T → R) (x y : X) :
    (operationalSetoid observe).r x y ↔ ∀ t, observe x t = observe y t := by
  exact ⟨fun h t => congrFun h t, fun h => funext h⟩

theorem quotient_complete {X : Type*} (s : Setoid X) :
    Complete s (projection s) := by
  intro x y
  exact ⟨Quotient.exact, Quotient.sound⟩

theorem quotient_factorization {X L : Type*} (s : Setoid X) (encode : X → L)
    (h : ∀ x y, s.r x y → encode x = encode y) :
    ∃! f : Quotient s → L, encode = f ∘ projection s := by
  refine ⟨factor s encode h, rfl, ?_⟩
  intro f hf
  funext q
  induction q using Quotient.inductionOn with | h x =>
    exact (congrFun hf x).symm

theorem complete_image_equivalence {X L : Type*} (s : Setoid X) (encode : X → L)
    (h : Complete s encode) :
    ∃ e : Quotient s ≃ Set.range encode, ∀ x, (e (projection s x)).val = encode x := by
  let f := factor s encode (fun x y => (h x y).mpr)
  have hf : Function.Injective f := factor_injective s encode h
  let g : Quotient s → Set.range encode := fun q => ⟨f q, by
    induction q using Quotient.inductionOn with | h x => exact ⟨x,rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      exact hf (congrArg Subtype.val hab)
    · rintro ⟨y,x,hx⟩
      refine ⟨projection s x, ?_⟩
      apply Subtype.ext
      exact hx
  exact ⟨Equiv.ofBijective g hg, fun _ => rfl⟩

theorem record_distinction_loss {X T R Rec : Type*} (observe : X → T → R)
    (record : X → Rec) (x y : X) (t : T)
    (hobs : observe x t ≠ observe y t) (hrec : record x = record y) :
    ¬ ∃ recover : Rec → Quotient (operationalSetoid observe),
      projection (operationalSetoid observe) = recover ∘ record := by
  rintro ⟨recover,hrecover⟩
  have hq : projection (operationalSetoid observe) x = projection (operationalSetoid observe) y := by
    rw [hrecover]
    exact congrArg recover hrec
  exact hobs (congrFun (Quotient.exact hq) t)

theorem partial_readout_boundary :
    CommonAgreement gapReadout 0 1 ∧ CommonAgreement gapReadout 1 2 ∧
    ¬ CommonAgreement gapReadout 0 2 ∧
    ¬ (operationalSetoid gapReadout).r 0 1 := by
  constructor
  · intro t a b _ hb
    simp [gapReadout] at hb
  constructor
  · intro t a b ha _
    simp [gapReadout] at ha
  constructor
  · intro h
    have hft : false = true := h () false true (by decide) (by decide)
    cases hft
  · intro h
    have he := congrFun h ()
    norm_num [gapReadout] at he
    cases he

theorem first_order_descent_boundary :
    (∀ x y : Bool, x = y → (⊤ : Setoid Bool).r x y) ∧
    ¬ ∃ f : Quotient (⊤ : Setoid Bool) → Bool,
      (id : Bool → Bool) = f ∘ projection ⊤ := by
  constructor
  · intro _ _ _
    trivial
  · rintro ⟨f,hf⟩
    have hq : projection (⊤ : Setoid Bool) false = projection ⊤ true := Quotient.sound trivial
    have hfq := congrArg f hq
    have hfalse := congrFun hf false
    have htrue := congrFun hf true
    have hft : false = true := hfalse.trans (hfq.trans htrue.symm)
    cases hft

theorem complete_carrier_unique_embedding {X L : Type*} (s : Setoid X) (encode : X → L)
    (h : Complete s encode) :
    ∃! f : Quotient s → L,
      Function.Injective f ∧ encode = f ∘ projection s ∧ Set.range f = Set.range encode := by
  let f := factor s encode (fun x y => (h x y).mpr)
  refine ⟨f, ⟨factor_injective s encode h, rfl, ?_⟩, ?_⟩
  · ext y
    constructor
    · rintro ⟨q,rfl⟩
      induction q using Quotient.inductionOn with | h x => exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨projection s x,rfl⟩
  · intro g hg
    funext q
    induction q using Quotient.inductionOn with | h x =>
      exact (congrFun hg.2.1 x).symm

end APFPaper10.HeldQuotients
