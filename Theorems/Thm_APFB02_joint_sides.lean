/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-13; not gated, not reviewed)
name: APFB02_joint_sides
title: Every combination of sides is held exactly when every joint side of the family passes B02's two tests; if the joint sides are in B02's domain, B02 gives every combination; and a family read the other way costs the same when the record relations do not depend on the reading
inputs_revision: 2026-11-14.1
revision_note: pass 36. The sentence tried here (a joint side of several distinctions is itself a distinction),
 read for every family, contradicts B02 (APFB02.no_joint_side_with_other_reading, Thm_APFB05_free_where_novel).
 It was withdrawn and is NOT what entered B02 at inputs revision 2026-11-14.1. The theorems are true as
 stated; the first carries that sentence as a hypothesis.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statements of 2026-11-13 23:32 HST ("reading is an action, a distinction is a thing.
 Taking a different action does not change the thing"; "2 needs to be derivable or something is missing from
 the 8"). FOUNDATION_INPUTS B02 in declared form. Def_APFPaper1_FamilyCost.
 Def_APFPaper5_K1_RegionSymmetries (AllSidesHeld). Thm_APFPaper5_Worlds_tied_pair.
consumes_inputs: B02 (APFB02.B02SourceMeaning) as a hypothesis in the first theorem. None in the others.
statement: a joint side of a family is the reading that is true exactly at the states holding one given
 combination of sides.
 (APFB02.all_sides_of_joint_sides_in_domain) if every joint side of a family is in B02's domain of
 distinctions, then under B02 every combination of sides is held by some raw state.
 (APFPaper5.K1.joint_sides_pass_the_tests) conversely, if every combination of sides is held and each
 distinction of a nonempty family is constant on physical objects, then every joint side is constant on
 physical objects and takes both values: it passes the two tests B02 sets for a distinction.
 (APFPaper1.Source.familyCost_other_reading) if the ledger's two record relations (sufficient, usesToRealize)
 hold of a distinction read the other way exactly when they hold of it, then a family read the other way has
 the same family cost.
reading: what the eight lack for "every combination of sides" is one sentence: a joint side of several
 distinctions is itself a distinction. With it B02 gives every combination; without it World T meets all
 eight with a combination missing.
not_claimed: that the sentence is, or should be, an input (only the author edits the inputs); that a joint
 side has a serving protocol (B02's third clause, not needed for the first theorem's conclusion but part of
 what membership in the domain asserts).
-/
import Definitions.Def_APF_B02_DeclaredInput
import Definitions.Def_APFPaper1_FamilyCost
import Definitions.Def_APFPaper5_K1_RegionSymmetries
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Function.Basic

set_option autoImplicit false

theorem APFB02.all_sides_of_joint_sides_in_domain {Context : Type*} {X Q P Record : Context → Type*}
    (Cont : (g : Context) → X g → Q g → Prop)
    (Delta : (g : Context) → (X g → Bool) → Prop)
    (maintained : (g : Context) → P g → Record g → Prop)
    (sufficient : (g : Context) → P g → (Record g → Prop) →
      {d : X g → Bool // Delta g d} → Prop)
    (usesToRealize : (g : Context) → P g →
      {d : X g → Bool // Delta g d} → (Record g → Prop) → Prop)
    (hB02 : APFB02.B02SourceMeaning Cont Delta maintained sufficient usesToRealize)
    (g : Context) {D : Type*} (reads : D → X g → Bool)
    (joint : (D → Bool) → X g → Bool)
    (hjoint : ∀ (v : D → Bool) (x : X g), joint v x = true ↔ ∀ d : D, reads d x = v d)
    (hdom : ∀ v : D → Bool, Delta g (joint v)) :
    APFPaper5.K1.AllSidesHeld reads := by
  intro v
  obtain ⟨_, ⟨x, y, hxy⟩, _⟩ := hB02 g ⟨joint v, hdom v⟩
  cases hx : joint v x
  · cases hy : joint v y
    · exact absurd (hx.trans hy.symm) hxy
    · exact ⟨y, (hjoint v y).mp hy⟩
  · exact ⟨x, (hjoint v x).mp hx⟩

theorem APFPaper5.K1.joint_sides_pass_the_tests {X Q D : Type*} [DecidableEq D] [Nonempty D]
    (Cont : X → Q → Prop) (reads : D → X → Bool)
    (hresp : ∀ (d : D) (x y : X), Cont x = Cont y → reads d x = reads d y)
    (hall : APFPaper5.K1.AllSidesHeld reads)
    (joint : (D → Bool) → X → Bool)
    (hjoint : ∀ (v : D → Bool) (x : X), joint v x = true ↔ ∀ d : D, reads d x = v d)
    (v : D → Bool) :
    (∀ x y : X, Cont x = Cont y → joint v x = joint v y) ∧ ∃ x y : X, joint v x ≠ joint v y := by
  constructor
  · intro x y h
    have e : (joint v x = true) ↔ (joint v y = true) := by
      rw [hjoint, hjoint]
      exact ⟨fun hx d => by rw [← hresp d x y h]; exact hx d,
        fun hy d => by rw [hresp d x y h]; exact hy d⟩
    cases hx : joint v x <;> cases hy : joint v y
    · rfl
    · exact absurd (e.mpr hy) (by rw [hx]; exact Bool.false_ne_true)
    · exact absurd (e.mp hx) (by rw [hy]; exact Bool.false_ne_true)
    · rfl
  · obtain ⟨d0⟩ := ‹Nonempty D›
    obtain ⟨x, hx⟩ := hall v
    obtain ⟨y, hy⟩ := hall (Function.update v d0 (!(v d0)))
    refine ⟨x, y, ?_⟩
    have hxt : joint v x = true := (hjoint v x).mpr hx
    have hyf : joint v y ≠ true := by
      intro h
      have h1 := (hjoint v y).mp h d0
      have h2 := hy d0
      rw [Function.update_self] at h2
      rw [h1] at h2
      cases hv : v d0 <;> rw [hv] at h2 <;> exact absurd h2 (by decide)
    rw [hxt]
    exact fun h => hyf h.symm

theorem APFPaper1.Source.familyCost_other_reading {D P R Record : Type*} [DecidableEq D]
    (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (other : D → D)
    (hsuf : ∀ (p : P) (sigma : Set Record) (d : D),
      sufficient p sigma (other d) ↔ sufficient p sigma d)
    (huse : ∀ (p : P) (d : D) (sigma : Set Record),
      usesToRealize p (other d) sigma ↔ usesToRealize p d sigma)
    (S : Finset D) :
    APFPaper1.Source.familyCost wholeResource calibration maintained sufficient usesToRealize
        (S.image other) =
      APFPaper1.Source.familyCost wholeResource calibration maintained sufficient usesToRealize S := by
  have hset : {c : ℝ | ∃ p : P,
      (∀ d ∈ S.image other, ∃ sigma : Set Record,
        sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ∧
      ((calibration (wholeResource p) : NNReal) : ℝ) = c} =
      {c : ℝ | ∃ p : P,
      (∀ d ∈ S, ∃ sigma : Set Record,
        sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ∧
      ((calibration (wholeResource p) : NNReal) : ℝ) = c} := by
    ext c
    constructor
    · rintro ⟨p, hp, hc⟩
      refine ⟨p, fun d hd => ?_, hc⟩
      obtain ⟨sigma, h1, h2, h3⟩ := hp (other d) (Finset.mem_image_of_mem other hd)
      exact ⟨sigma, h1, (hsuf p sigma d).mp h2, (huse p d sigma).mp h3⟩
    · rintro ⟨p, hp, hc⟩
      refine ⟨p, fun e he => ?_, hc⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨sigma, h1, h2, h3⟩ := hp d hd
      exact ⟨sigma, h1, (hsuf p sigma d).mpr h2, (huse p d sigma).mpr h3⟩
  exact congrArg sInf hset
