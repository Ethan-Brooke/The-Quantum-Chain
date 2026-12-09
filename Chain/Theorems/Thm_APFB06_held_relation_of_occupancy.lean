/-
APF Foundation Ledger — theorem node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-13; not
 gated, not reviewed, not released, not built on the build box)
name: APFB06_held_relation_of_occupancy
title: Inside the family B06 says is held, "needs a new record" is just "tested and support-novel"; so if actual joint alignments hold a relation, HeldRelationExists follows and B05 prices it
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFB06_AlignmentHoldsRelation (PROPOSED); Def_APFB06_HeldRelation; Thm_APFB06_held_family_on_
 distinctions (and through it RULING_joint_class_2026-11-13); the declared forms of B05 and B06, unchanged.
consumes_inputs: B06 in every statement, B02 through its descent clause, B05 in held_relation_pays_floor.
named_hypothesis: hrel, every actual joint alignment holds a relation (Def_APFB06_AlignmentHoldsRelation).
 This is the 2026-11-12 reading of "irreducibly joint", stated of the supplied set actualJoint. It is NOT
 derived: see Thm_APFB06_held_relation_worlds for a world of the eight declared forms without it.
statement: (needsNewRecord_iff_inside_held) under B06 there is an actual joint alignment such that, for S and
 r with r and S inside its held family, NeedsNewRecord S r holds exactly when r is tested and support-novel
 over S: the two admissibility clauses come from B06.
 (heldRelationExists_of_alignments_hold_relation) under B06 and hrel, HeldRelationExists.
 (held_relation_pays_floor) under B05, B06 and hrel: some actual joint alignment has, inside its held
 family, a nonempty S and a task r outside S with cost of S plus the floor at most the cost of S with r.
not_claimed: hrel; that r is the relation between members of S in any further sense; any disturbance.
-/
import Definitions.Def_APFB06_AlignmentHoldsRelation
import Definitions.Def_APFB06_HeldRelation
import Theorems.Thm_APFB06_held_family_on_distinctions
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open APFPaper1.Source

namespace APFB06

theorem needsNewRecord_iff_inside_held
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
      ∀ (S : Finset {d : X o.1 → Bool // Delta o.1 d}) (r : {d : X o.1 → Bool // Delta o.1 d}),
        insert r S ⊆ heldDistinctions (Cont o.1) (Delta o.1) (hresp o.1) o.2 →
        (NeedsNewRecord (wholeResource o.1) (calibration o.1) (maintained o.1) (sufficient o.1)
            (usesToRealize o.1) (tested o.1) (C o.1 : ℝ) S r ↔
          tested o.1 r ∧
            supportNovel (wholeResource o.1) (calibration o.1) (maintained o.1) (sufficient o.1)
              (usesToRealize o.1) S r) := by
  obtain ⟨o, ho, _, _, hadm⟩ := held_family_admissible_on_distinctions Cont Delta hresp
    protocols maintained sufficient usesToRealize wholeResource calibration C actualJoint hB06
  exact ⟨o, ho, fun S r hsub =>
    ⟨fun h => ⟨h.1, h.2.2.2⟩,
     fun h => ⟨h.1, hadm S (fun d hd => hsub (Finset.mem_insert_of_mem hd)),
       hadm (insert r S) hsub, h.2⟩⟩⟩

theorem heldRelationExists_of_alignments_hold_relation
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
    (actualJoint : Set (Sigma fun g =>
      OriginalAlignment (Cont g) (physicalDomain (Cont g) (Delta g) (hresp g))))
    (hB06 : AmendedB06_20260914 Cont
      (fun g => physicalDomain (Cont g) (Delta g) (hresp g)) protocols
      (fun g => extensionalJoint (maintained g)
        (fun p s t => sufficient g p s (taskEquiv (Cont g) (Delta g) (hresp g) t))
        (fun p t s => usesToRealize g p (taskEquiv (Cont g) (Delta g) (hresp g) t) s))
      wholeResource calibration C actualJoint)
    (hrel : ∀ o : Sigma fun g =>
        OriginalAlignment (Cont g) (physicalDomain (Cont g) (Delta g) (hresp g)),
      o ∈ actualJoint →
      AlignmentHoldsRelation (Cont o.1) (Delta o.1) (hresp o.1) (wholeResource o.1)
        (calibration o.1) (maintained o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) o.2) :
    HeldRelationExists (D := fun g => {d : X g → Bool // Delta g d})
      wholeResource calibration maintained sufficient usesToRealize tested
      (fun g => (C g : ℝ)) := by
  obtain ⟨o, ho, _, _, hadm⟩ := held_family_admissible_on_distinctions Cont Delta hresp
    protocols maintained sufficient usesToRealize wholeResource calibration C actualJoint hB06
  obtain ⟨S, r, hne, hr, hsub, htest, hnov⟩ := hrel o ho
  exact ⟨o.1, S, r, hne, hr, htest, hadm S (fun d hd => hsub (Finset.mem_insert_of_mem hd)),
    hadm (insert r S) hsub, hnov⟩

theorem held_relation_pays_floor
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
      wholeResource calibration C actualJoint)
    (hrel : ∀ o : Sigma fun g =>
        OriginalAlignment (Cont g) (physicalDomain (Cont g) (Delta g) (hresp g)),
      o ∈ actualJoint →
      AlignmentHoldsRelation (Cont o.1) (Delta o.1) (hresp o.1) (wholeResource o.1)
        (calibration o.1) (maintained o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) o.2) :
    ∃ o : Sigma fun g => OriginalAlignment (Cont g) (physicalDomain (Cont g) (Delta g) (hresp g)),
      o ∈ actualJoint ∧ 0 < epsilon o.1 ∧
      ∃ (S : Finset {d : X o.1 → Bool // Delta o.1 d}) (r : {d : X o.1 → Bool // Delta o.1 d}),
        S.Nonempty ∧ r ∉ S ∧
        insert r S ⊆ heldDistinctions (Cont o.1) (Delta o.1) (hresp o.1) o.2 ∧
        familyCost (wholeResource o.1) (calibration o.1) (maintained o.1) (sufficient o.1)
            (usesToRealize o.1) S + epsilon o.1 ≤
          familyCost (wholeResource o.1) (calibration o.1) (maintained o.1) (sufficient o.1)
            (usesToRealize o.1) (insert r S) := by
  obtain ⟨o, ho, heps, hfloor⟩ := held_family_marginal_floor Cont Delta hresp protocols
    maintained sufficient usesToRealize wholeResource calibration C tested epsilon actualJoint
    hB05 hB06
  obtain ⟨S, r, hne, hr, hsub, htest, hnov⟩ := hrel o ho
  have h := hfloor S r (fun d hd => hsub (Finset.mem_insert_of_mem hd))
    (hsub (Finset.mem_insert_self r S)) htest hnov
  exact ⟨o, ho, heps, S, r, hne, hr, hsub, by linarith⟩

end APFB06

#print axioms APFB06.needsNewRecord_iff_inside_held
#print axioms APFB06.heldRelationExists_of_alignments_hold_relation
#print axioms APFB06.held_relation_pays_floor
