/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFB02_between_down_to_one_distinction
title: From B02's second sentence: between two states of which one holds no less and gains two sides, a third is held; where only one side is gained nothing is between; and every pattern of sides is held
inputs_revision: 2026-11-20.2 (the form of B02's second sentence is the one typed at 2026-11-14.1; its
 wording is unchanged; NOT restated against the other Claude seat's bundle v54)
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 bd95d7f80ca8868919c83d2683da6d946547b5c9f59f452a060284d1126eb64a), kept in Old/ as
 Thm_APFB02_between_down_to_one_distinction_pre-restating_v189_2026-11-21.lean. No declaration is changed.
 THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-18.3, and this
 entry. Nothing else.
 WHAT WAS INSTALLED SINCE 2026-11-18.3, in the words of the installed file (FOUNDATION_INPUTS revision
 2026-11-20.2, sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252, revision_history,
 field "change"):
 - 2026-11-20.2: "Four items. (1) B06: after its first four sentences, six sentences are replaced by four and
 three are kept word for word, with amendment_20261120; the new sentences are: "To draw a distinction is to
 keep its record: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record." "Every process pays epsilon for each record it keeps, and
 nothing else, where epsilon is positive and fixed by the context." "In every context some protocol draws no
 distinction." "The occupant draws exactly its family, and every part of that family is drawn alone by some
 protocol." (2) B03 is retired as an input and kept as a derived statement; its entry moves word for word to
 historical_identifiers. (3) B05 likewise. (4) B07a and B07b each gain a note,
 note_20261120_protocol_binding; their wording, scope and forms are unchanged. B01, B02 and B04 are
 unchanged. The commitments are six: B01, B02, B04, B06, B07a, B07b. These are the four items of proposed
 revision 2026-11-18.1, which was drafted against revision 2026-11-17.4 and never installed, drawn again on
 revision 2026-11-18.3 with one word changed: the third new sentence says "process" where it said "protocol".
 A first redrawing, proposed revision 2026-11-20.1, was not installed and is superseded by this one; no
 sentence of any commitment differs between the two."
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 3 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05. 3 of the
 3 are files of the two seats named for an input (Def_APFB.. or Thm_APFB..): drafts that type a sentence, a
 reading or a supplied world. This entry does not say that any of them is the form of an input.
 HOW TO READ THE REST OF THIS HEADER: it is left as written against revision 2026-11-18.3. Where it names
 2026-11-18.3 or an earlier revision as the one in force, counts eight commitments or eight declared forms,
 calls B03 or B05 an input, speaks of B06 by sentences as they then stood, or says that a wording or a
 revision now in the list above is proposed or not installed: that was so when it was written and is to be
 read against the list above.
 NOT SAID BY THIS ENTRY: that any theorem of this file follows from the inputs at revision 2026-11-20.2, or
 that a supplied world of this file is a world of them. Each theorem stands as before, on its named
 hypotheses or on its supplied world. The gate policy in force (2026-11-20.inputs.1, sha256
 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) says of earlier acceptances: "immutable;
 dependency compatibility must be established separately; no stale-basis waiver". This entry establishes no
 such compatibility. Proposed revision 2026-11-20.3 is NOT installed. No lane; no claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFB02_HeldSideOrder; Def_APFB02_EachTakesBothSides (APFB02.EveryCombinationHeld).
 FOUNDATION_INPUTS.json revision 2026-11-18.3, B02, second sentence. The author, 2026-11-18 23:21 PST: "yes,
 density is going to fall out of this". RULING_fineness_across_regions_2026-11-14 ("to any fineness" is said
 across larger and larger regions; at one interface the fineness may stop).
consumes_inputs: B02's second sentence, as the hypothesis hheld. Nothing else.
statement: (a_state_is_held_between) if y holds no less than x on a family and gains the sides of two
 different distinctions of it, some state z holds no less than x, y holds no less than z, z gains the first
 side over x, and y gains the second over z. (nothing_is_between_one_gain) with no hypothesis from the
 inputs: if x and y read alike on a family but for one distinction, any state between them reads on the
 family like x or like y. (every_pattern_of_sides_is_held) with finitely many distinctions, every pattern of
 sides is the pattern some state holds. (holdsNoLess_iff_sidesHeld_le) holding no less on all the
 distinctions is the order of the patterns.
reading: this is the part of the author's "density" that does follow from the eight. At one context the held
 states are as dense as they can be: between any two that are more than one distinction apart a third is
 held, and the floor is one distinction. It is denseness of what can be held, said of one context. It is
 not yet an order in time (that needs records not to be released), and it stops at the floor, as ruled on
 2026-11-14.
not_claimed: that "holds no less" is "later"; that the state between is ever realized (B02 says held by
 some potential state); anything across two contexts; any cone of light.
-/
import Definitions.Def_APFB02_HeldSideOrder
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Basic

set_option autoImplicit false
namespace APFB02

/-- Between two states two gains apart, a third is held. -/
theorem a_state_is_held_between {X D : Type*} [DecidableEq D] (reads : D → X → Bool)
    (hheld : EveryCombinationHeld reads) (S : Finset D) (x y : X)
    (hxy : HoldsNoLess reads S x y) (d₁ d₂ : D) (h₁ : d₁ ∈ S) (h₂ : d₂ ∈ S) (hne : d₁ ≠ d₂)
    (g₁ : GainsSide reads d₁ x y) (g₂ : GainsSide reads d₂ x y) :
    ∃ z : X, HoldsNoLess reads S x z ∧ HoldsNoLess reads S z y ∧
      GainsSide reads d₁ x z ∧ GainsSide reads d₂ z y := by
  obtain ⟨z, hz⟩ := hheld S (fun d => if d = d₁ then true else reads d x)
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro d hd hdx
    rw [hz d hd]
    by_cases h : d = d₁
    · simp [h]
    · simp [h, hdx]
  · intro d hd hdz
    rw [hz d hd] at hdz
    by_cases h : d = d₁
    · rw [h]
      exact g₁.2
    · simp only [h, if_false] at hdz
      exact hxy d hd hdz
  · refine ⟨g₁.1, ?_⟩
    rw [hz d₁ h₁]
    simp
  · refine ⟨?_, g₂.2⟩
    rw [hz d₂ h₂]
    simp [hne.symm, g₂.1]

/-- Where only one side is gained, nothing is between. -/
theorem nothing_is_between_one_gain {X D : Type*} (reads : D → X → Bool) (S : Finset D)
    (x y z : X) (d₀ : D) (hagree : ∀ d ∈ S, d ≠ d₀ → reads d x = reads d y)
    (hxz : HoldsNoLess reads S x z) (hzy : HoldsNoLess reads S z y) :
    (∀ d ∈ S, reads d z = reads d x) ∨ (∀ d ∈ S, reads d z = reads d y) := by
  have hoff : ∀ d ∈ S, d ≠ d₀ → reads d z = reads d x := by
    intro d hd hne
    have hxy := hagree d hd hne
    by_cases hx : reads d x = true
    · rw [hx]
      exact hxz d hd hx
    · have hxf : reads d x = false := by simpa using hx
      rw [hxf]
      by_contra hzt
      have hzt' : reads d z = true := by simpa using hzt
      have hyt := hzy d hd hzt'
      rw [← hxy, hxf] at hyt
      exact absurd hyt (by decide)
  by_cases h0 : reads d₀ z = reads d₀ x
  · left
    intro d hd
    by_cases hne : d = d₀
    · rw [hne]
      exact h0
    · exact hoff d hd hne
  · right
    intro d hd
    by_cases hne : d = d₀
    · rw [hne]
      rw [hne] at hd
      by_cases hx : reads d₀ x = true
      · exact absurd ((hxz d₀ hd hx).trans hx.symm) h0
      · have hxf : reads d₀ x = false := by simpa using hx
        have hzt : reads d₀ z = true := by
          rw [hxf] at h0
          simpa using h0
        rw [hzt]
        exact (hzy d₀ hd hzt).symm
    · rw [hoff d hd hne]
      exact hagree d hd hne

/-- With finitely many distinctions, every pattern of sides is the pattern some state holds. -/
theorem every_pattern_of_sides_is_held {X D : Type*} [Fintype D] (reads : D → X → Bool)
    (hheld : EveryCombinationHeld reads) : Function.Surjective (sidesHeld reads) := by
  intro v
  obtain ⟨x, hx⟩ := hheld Finset.univ v
  exact ⟨x, funext fun d => hx d (Finset.mem_univ d)⟩

/-- Holding no less on all the distinctions is the order of the patterns. -/
theorem holdsNoLess_iff_sidesHeld_le {X D : Type*} [Fintype D] (reads : D → X → Bool) (x y : X) :
    HoldsNoLess reads Finset.univ x y ↔ sidesHeld reads x ≤ sidesHeld reads y := by
  constructor
  · intro h d
    exact Bool.le_iff_imp.mpr (h d (Finset.mem_univ d))
  · intro h d _
    exact Bool.le_iff_imp.mp (h d)

end APFB02
