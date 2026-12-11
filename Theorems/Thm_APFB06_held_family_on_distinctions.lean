/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-13; not
 gated, not reviewed, not released, not built on the build box)
name: APFB06_held_family_on_distinctions
title: The family B06 says is held, written as raw distinctions, is ledger-admissible in the vocabulary of B02, B03 and B05; B03 and B05 then apply to it
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFB06_PhysicalDomain; Def_APFB06_ExtensionalJoint and the author's ruling of 2026-11-13 15:54 HST
 (RULING_joint_class_2026-11-13: B06's joint class is the extensional one); Thm_APFB06_extensional_joint_class;
 Thm_APFPaper1_familyCost_relabel; Thm_APFPaper1_familyCost_mono; the declared forms of B02, B03, B05 and
 B06, unchanged. Paper 1 Supplement v9.28:1313-1322 (descent), 1761 (a tested distinction is a physical
 distinction taken as a task).
consumes_inputs: B06 in every statement. B02 only through its descent clause (hresp; the corollary
 `_of_B02` takes B02 itself). B03 in held_family_cost_pos. B05 in held_family_marginal_floor.
how the inputs share data here: one continuation relation, one protocol set, one record set, one bill, one
 `maintained`, `sufficient` and `usesToRealize`, all typed on the raw distinctions of B02's domain Delta.
 B03 and B05 take their distinction type to be that domain. B06 takes its distinction set to be that domain
 read on physical objects, its joint class to be the extensional one (the ruling), and its record data to
 be the same data read through the correspondence between tasks and raw distinctions.
statement: (held_family_admissible_on_distinctions) there is an actual joint alignment whose carried family,
 written as raw distinctions, is nonempty, is drawn at a raw representative of the carrier, and has every
 subfamily ledger-admissible at the context's capacity in the B03/B05 vocabulary.
 (held_family_cost_pos) with B03: that family's cost is positive and at most the capacity, so the capacity
 of the occupied context is positive.
 (held_family_marginal_floor) with B05: inside that family, adding a tested distinction that is support-novel
 over a subfamily raises the cost by at least the floor.
not_claimed: that B06's distinction set and record data ARE the ones built here (that is the instantiation,
 the same one the two-object worlds use); any chain bound; HeldRelationExists; anything about where a
 protocol ends; that `tested` holds of anything.
-/
import Definitions.Def_APFB06_PhysicalDomain
import Definitions.Def_APF_B02_DeclaredInput
import Definitions.Def_APF_B03_DeclaredInput_r2
import Definitions.Def_APF_B05_DeclaredInput_r2
import Theorems.Thm_APFB06_extensional_joint_class
import Theorems.Thm_APFPaper1_familyCost_relabel
import Theorems.Thm_APFPaper1_familyCost_mono

set_option autoImplicit false
open APFPaper1.Source

namespace APFB06

theorem held_family_admissible_on_distinctions
    {Context : Type*} {X Q Resource Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (hresp : ∀ (g : Context) (d : {d : X g → Bool // Delta g d}) (x y : X g),
      Cont g x = Cont g y → d.val x = d.val y)
    (protocols : (g : Context) → Set (Q g))
    (maintained : (g : Context) → {p // p ∈ protocols g} → Set (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      {d : X g → Bool // Delta g d} → Set (Record g) → Prop)
    (wholeResource : (g : Context) → {p // p ∈ protocols g} → Resource g)
    (calibration : (g : Context) → Resource g → NNReal)
    (C : Context → NNReal)
    (actualJoint : Set (Sigma fun g =>
      OriginalAlignment (Cont g) (physicalDomain (Cont g) (Delta g) (hresp g))))
    (hB06 : AmendedB06_20260914 Cont
      (fun g => physicalDomain (Cont g) (Delta g) (hresp g)) protocols
      (fun g => extensionalJoint (maintained g)
        (fun p s t => sufficient g p s (taskEquiv (Cont g) (Delta g) (hresp g) t))
        (fun p t s => usesToRealize g p (taskEquiv (Cont g) (Delta g) (hresp g) t) s))
      wholeResource calibration C actualJoint) :
    ∃ o : Sigma fun g => OriginalAlignment (Cont g) (physicalDomain (Cont g) (Delta g) (hresp g)),
      o ∈ actualJoint ∧
      (heldDistinctions (Cont o.1) (Delta o.1) (hresp o.1) o.2).Nonempty ∧
      (∃ x : X o.1, APFB01.physicalClass (Cont o.1) x = o.2.carrier ∧
        ∀ d ∈ heldDistinctions (Cont o.1) (Delta o.1) (hresp o.1) o.2, d.val x = true) ∧
      ∀ S' : Finset {d : X o.1 → Bool // Delta o.1 d},
        S' ⊆ heldDistinctions (Cont o.1) (Delta o.1) (hresp o.1) o.2 →
        familyAdmissible (wholeResource o.1) (calibration o.1) (maintained o.1) (sufficient o.1)
          (usesToRealize o.1) (C o.1 : ℝ) S' := by
  obtain ⟨o, ho, hne, hadm, _⟩ := occupant_family_admissible Cont
    (fun g => physicalDomain (Cont g) (Delta g) (hresp g)) protocols maintained
    (fun g p s t => sufficient g p s (taskEquiv (Cont g) (Delta g) (hresp g) t))
    (fun g p t s => usesToRealize g p (taskEquiv (Cont g) (Delta g) (hresp g) t) s)
    wholeResource calibration C actualJoint hB06
  refine ⟨o, ho, Finset.map_nonempty.mpr hne, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := Quot.exists_rep o.2.carrier
    refine ⟨x, hx, fun d hd => ?_⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hd
    have hc : APFB01.physicalClass (Cont o.1) x = o.2.carrier := hx
    show t.val (APFB01.physicalClass (Cont o.1) x) = true
    rw [hc]
    exact o.2.active t ht
  · intro S' hS'
    obtain ⟨T', hT', rfl⟩ := exists_subfamily_of_subset_map
      (taskEquiv (Cont o.1) (Delta o.1) (hresp o.1)) o.2.carried S' hS'
    exact (familyAdmissible_map_iff (taskEquiv (Cont o.1) (Delta o.1) (hresp o.1)).toEmbedding
      (wholeResource o.1) (calibration o.1) (maintained o.1) (sufficient o.1) (usesToRealize o.1)
      (C o.1 : ℝ) T').mpr (hadm T' hT')

/-- The same, with the descent of the domain taken from B02 itself. -/
theorem held_family_admissible_on_distinctions_of_B02
    {Context : Type*} {X Q Resource Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (protocols : (g : Context) → Set (Q g))
    (maintained : (g : Context) → {p // p ∈ protocols g} → Set (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      {d : X g → Bool // Delta g d} → Set (Record g) → Prop)
    (wholeResource : (g : Context) → {p // p ∈ protocols g} → Resource g)
    (calibration : (g : Context) → Resource g → NNReal)
    (C : Context → NNReal)
    (hB02 : APFB02.B02SourceMeaning Cont Delta maintained sufficient usesToRealize)
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont g)
      (physicalDomain (Cont g) (Delta g) (fun d => (hB02 g d).1))))
    (hB06 : AmendedB06_20260914 Cont
      (fun g => physicalDomain (Cont g) (Delta g) (fun d => (hB02 g d).1)) protocols
      (fun g => extensionalJoint (maintained g)
        (fun p s t => sufficient g p s (taskEquiv (Cont g) (Delta g) (fun d => (hB02 g d).1) t))
        (fun p t s => usesToRealize g p (taskEquiv (Cont g) (Delta g) (fun d => (hB02 g d).1) t) s))
      wholeResource calibration C actualJoint) :
    ∃ o : Sigma fun g => OriginalAlignment (Cont g)
        (physicalDomain (Cont g) (Delta g) (fun d => (hB02 g d).1)),
      o ∈ actualJoint ∧
      (heldDistinctions (Cont o.1) (Delta o.1) (fun d => (hB02 o.1 d).1) o.2).Nonempty ∧
      ∀ S' : Finset {d : X o.1 → Bool // Delta o.1 d},
        S' ⊆ heldDistinctions (Cont o.1) (Delta o.1) (fun d => (hB02 o.1 d).1) o.2 →
        familyAdmissible (wholeResource o.1) (calibration o.1) (maintained o.1) (sufficient o.1)
          (usesToRealize o.1) (C o.1 : ℝ) S' := by
  obtain ⟨o, ho, hne, _, hadm⟩ := held_family_admissible_on_distinctions Cont Delta
    (fun g d => (hB02 g d).1) protocols maintained sufficient usesToRealize wholeResource
    calibration C actualJoint hB06
  exact ⟨o, ho, hne, hadm⟩

/-- With B03: the held family costs something, and what it costs is within capacity. -/
theorem held_family_cost_pos
    {Context : Type*} {X Q Resource Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (hresp : ∀ (g : Context) (d : {d : X g → Bool // Delta g d}) (x y : X g),
      Cont g x = Cont g y → d.val x = d.val y)
    (protocols : (g : Context) → Set (Q g))
    (maintained : (g : Context) → {p // p ∈ protocols g} → Set (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      {d : X g → Bool // Delta g d} → Set (Record g) → Prop)
    (wholeResource : (g : Context) → {p // p ∈ protocols g} → Resource g)
    (calibration : (g : Context) → Resource g → NNReal)
    (C : Context → NNReal)
    (actualJoint : Set (Sigma fun g =>
      OriginalAlignment (Cont g) (physicalDomain (Cont g) (Delta g) (hresp g))))
    (hB03 : APFB03.B03TaskCost (D := fun g => {d : X g → Bool // Delta g d})
      wholeResource calibration maintained sufficient usesToRealize)
    (hB06 : AmendedB06_20260914 Cont
      (fun g => physicalDomain (Cont g) (Delta g) (hresp g)) protocols
      (fun g => extensionalJoint (maintained g)
        (fun p s t => sufficient g p s (taskEquiv (Cont g) (Delta g) (hresp g) t))
        (fun p t s => usesToRealize g p (taskEquiv (Cont g) (Delta g) (hresp g) t) s))
      wholeResource calibration C actualJoint) :
    ∃ o : Sigma fun g => OriginalAlignment (Cont g) (physicalDomain (Cont g) (Delta g) (hresp g)),
      o ∈ actualJoint ∧
      0 < familyCost (wholeResource o.1) (calibration o.1) (maintained o.1) (sufficient o.1)
        (usesToRealize o.1) (heldDistinctions (Cont o.1) (Delta o.1) (hresp o.1) o.2) ∧
      familyCost (wholeResource o.1) (calibration o.1) (maintained o.1) (sufficient o.1)
        (usesToRealize o.1) (heldDistinctions (Cont o.1) (Delta o.1) (hresp o.1) o.2) ≤
          (C o.1 : ℝ) ∧
      0 < (C o.1 : ℝ) := by
  obtain ⟨o, ho, ⟨d, hd⟩, _, hadm⟩ := held_family_admissible_on_distinctions Cont Delta hresp
    protocols maintained sufficient usesToRealize wholeResource calibration C actualJoint hB06
  have hS := hadm _ (Finset.Subset.refl _)
  have h1 : 0 < familyCost (wholeResource o.1) (calibration o.1) (maintained o.1)
      (sufficient o.1) (usesToRealize o.1) {d} := hB03 o.1 d
  have h2 := familyCost_mono (wholeResource o.1) (calibration o.1) (maintained o.1)
    (sufficient o.1) (usesToRealize o.1) (Finset.singleton_subset_iff.mpr hd) hS.1
  have h3 := lt_of_lt_of_le h1 h2
  exact ⟨o, ho, h3, hS.2, lt_of_lt_of_le h3 hS.2⟩

/-- With B05: inside the held family, a tested support-novel addition costs at least the floor. -/
theorem held_family_marginal_floor
    {Context : Type*} {X Q Resource Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    [∀ g, DecidableEq {d : X g → Bool // Delta g d}]
    (hresp : ∀ (g : Context) (d : {d : X g → Bool // Delta g d}) (x y : X g),
      Cont g x = Cont g y → d.val x = d.val y)
    (protocols : (g : Context) → Set (Q g))
    (maintained : (g : Context) → {p // p ∈ protocols g} → Set (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      {d : X g → Bool // Delta g d} → Set (Record g) → Prop)
    (wholeResource : (g : Context) → {p // p ∈ protocols g} → Resource g)
    (calibration : (g : Context) → Resource g → NNReal)
    (C : Context → NNReal)
    (tested : (g : Context) → {d : X g → Bool // Delta g d} → Prop)
    (epsilon : Context → ℝ)
    (actualJoint : Set (Sigma fun g =>
      OriginalAlignment (Cont g) (physicalDomain (Cont g) (Delta g) (hresp g))))
    (hB05 : APFB05.MarginalFloor (D := fun g => {d : X g → Bool // Delta g d})
      wholeResource calibration maintained sufficient usesToRealize tested
      (fun g => (C g : ℝ)) epsilon)
    (hB06 : AmendedB06_20260914 Cont
      (fun g => physicalDomain (Cont g) (Delta g) (hresp g)) protocols
      (fun g => extensionalJoint (maintained g)
        (fun p s t => sufficient g p s (taskEquiv (Cont g) (Delta g) (hresp g) t))
        (fun p t s => usesToRealize g p (taskEquiv (Cont g) (Delta g) (hresp g) t) s))
      wholeResource calibration C actualJoint) :
    ∃ o : Sigma fun g => OriginalAlignment (Cont g) (physicalDomain (Cont g) (Delta g) (hresp g)),
      o ∈ actualJoint ∧ 0 < epsilon o.1 ∧
      ∀ (S' : Finset {d : X o.1 → Bool // Delta o.1 d}) (d : {d : X o.1 → Bool // Delta o.1 d}),
        S' ⊆ heldDistinctions (Cont o.1) (Delta o.1) (hresp o.1) o.2 →
        d ∈ heldDistinctions (Cont o.1) (Delta o.1) (hresp o.1) o.2 →
        tested o.1 d →
        supportNovel (wholeResource o.1) (calibration o.1) (maintained o.1) (sufficient o.1)
          (usesToRealize o.1) S' d →
        epsilon o.1 ≤
          familyCost (wholeResource o.1) (calibration o.1) (maintained o.1) (sufficient o.1)
            (usesToRealize o.1) (insert d S') -
          familyCost (wholeResource o.1) (calibration o.1) (maintained o.1) (sufficient o.1)
            (usesToRealize o.1) S' := by
  obtain ⟨o, ho, _, _, hadm⟩ := held_family_admissible_on_distinctions Cont Delta hresp
    protocols maintained sufficient usesToRealize wholeResource calibration C actualJoint hB06
  refine ⟨o, ho, (hB05 o.1).1, fun S' d hS' hd htest hnov => ?_⟩
  exact (hB05 o.1).2 S' d htest (hadm S' hS') (hadm (insert d S') (Finset.insert_subset hd hS')) hnov

end APFB06

#print axioms APFB06.held_family_admissible_on_distinctions
#print axioms APFB06.held_family_admissible_on_distinctions_of_B02
#print axioms APFB06.held_family_cost_pos
#print axioms APFB06.held_family_marginal_floor
