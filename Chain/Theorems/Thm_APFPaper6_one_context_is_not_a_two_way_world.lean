/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_one_context_is_not_a_two_way_world
title: At one context B02's second sentence holds everything between, the cone read there is "at most one side gained", every distinction is a way of its own, a context of exactly two distinctions is an order with two ways, and a context of three or more fills none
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
 96e7087cc4a4fa7c2d0522b8086f0bc4ac67004021f7ceb7f47bf67eaeb32dfb), kept in Old/ as
 Thm_APFPaper6_one_context_is_not_a_two_way_world_pre-restating_v189_2026-11-21.lean. No declaration is
 changed. THE RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 8 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05. 4 of the
 8 are files of the two seats named for an input (Def_APFB.. or Thm_APFB..): drafts that type a sentence, a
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
source: Def_APFPaper6_OrderCone, Def_APFB02_HeldSideOrder, Thm_APFPaper6_cone_from_the_order,
 Thm_APFPaper6_two_way_cone, Thm_APFB02_between_down_to_one_distinction. FOUNDATION_INPUTS.json revision
 2026-11-18.3, B02, second sentence. The author, 2026-11-18 23:21 PST ("yes, density is going to fall out of
 this") and 2026-11-14 ("jointness stops at pairs", RULING_jointness_stops_at_pairs_2026-11-14, read by
 levels since).
consumes_inputs: B02's second sentence, as the hypothesis hheld of the_sides_held_hold_all_between and
 on_the_cone_at_one_context_iff. The other results are about patterns of sides and consume nothing.
statement: (gain_of_le_of_ne, not_true_le_false) of two sides in order and different, the first is false and
 the second true; true is not below false.
 (pattern_onCone_iff) for patterns of sides, t is on the cone of s exactly when t holds no less and at most
 one distinction differs. (the_sides_held_hold_all_between) under B02's second sentence, with finitely many
 distinctions, the patterns the states hold are all the patterns between. (on_the_cone_at_one_context_iff)
 so for two states, on the cone means holds no less and gains at most one side.
 (one_side_is_on_the_cone_of_none, two_single_sides_are_not_ordered) the pattern holding one side is on the
 cone of the pattern holding none, and two such patterns for different distinctions are not ordered.
 (a_context_of_three_fills_no_two_way_world) where there are three different distinctions, no placing of
 the patterns of sides in a product of two linear orders holds everything between.
 (a_context_of_two_fills_a_two_way_world) where there are exactly two distinctions, the patterns of sides
 are placed in the product of two two-valued orders with everything between held.
reading: the denseness that the inputs give is real, and it is the denseness the cone needs
 (Thm_APFPaper6_cone_from_the_order). But the cone it serves at one context is not the cone of light. There
 each distinction is a way of its own, as many ways as distinctions, and from three on that is no world
 with two ways. So the cone of light is not the order of sides at one context. If it is an order of
 records at all, it is an order across contexts, and no such order is typed anywhere on file.
not_claimed: that two is the number of ways of the world; that a cone in three dimensions of space is a
 product of ways (it is not); anything on why pairs are singled out.
-/
import Definitions.Def_APFPaper6_OrderCone
import Definitions.Def_APFB02_HeldSideOrder
import Theorems.Thm_APFPaper6_cone_from_the_order
import Theorems.Thm_APFPaper6_two_way_cone
import Theorems.Thm_APFB02_between_down_to_one_distinction
import Mathlib.Data.Bool.Basic
import Mathlib.Order.Basic

set_option autoImplicit false
namespace APFPaper6.OneContext

open APFPaper6.OrderCone

theorem gain_of_le_of_ne {a b : Bool} (hle : a ≤ b) (hne : a ≠ b) : a = false ∧ b = true := by
  revert hle hne
  cases a <;> cases b <;> decide

theorem not_true_le_false : ¬ ((true : Bool) ≤ false) := by decide

/-- For patterns of sides: on the cone means holds no less and at most one distinction differs. -/
theorem pattern_onCone_iff {D : Type*} [DecidableEq D] (s t : D → Bool) :
    OnCone s t ↔ s ≤ t ∧ ∀ d d' : D, s d ≠ t d → s d' ≠ t d' → d = d' := by
  constructor
  · rintro ⟨hle, hch⟩
    refine ⟨hle, ?_⟩
    intro d d' hd hd'
    by_contra hne
    obtain ⟨hs, ht⟩ := gain_of_le_of_ne (hle d) hd
    obtain ⟨hs', ht'⟩ := gain_of_le_of_ne (hle d') hd'
    have hne' : d' ≠ d := fun h => hne h.symm
    have hp : Function.update s d true ∈ Set.Icc s t := by
      constructor
      · intro e
        by_cases he : e = d
        · rw [he, Function.update_self, hs]
          exact Bool.false_le _
        · rw [Function.update_of_ne he]
      · intro e
        by_cases he : e = d
        · rw [he, Function.update_self, ht]
        · rw [Function.update_of_ne he]
          exact hle e
    have hq : Function.update s d' true ∈ Set.Icc s t := by
      constructor
      · intro e
        by_cases he : e = d'
        · rw [he, Function.update_self, hs']
          exact Bool.false_le _
        · rw [Function.update_of_ne he]
      · intro e
        by_cases he : e = d'
        · rw [he, Function.update_self, ht']
        · rw [Function.update_of_ne he]
          exact hle e
    have hpq : Function.update s d true ≠ Function.update s d' true := by
      intro h
      have h' := congrFun h d
      rw [Function.update_self, Function.update_of_ne hne, hs] at h'
      exact absurd h' (by decide)
    rcases hch hp hq hpq with h | h
    · have h' := h d
      rw [Function.update_self, Function.update_of_ne hne, hs] at h'
      exact not_true_le_false h'
    · have h' := h d'
      rw [Function.update_self, Function.update_of_ne hne', hs'] at h'
      exact not_true_le_false h'
  · rintro ⟨hle, hone⟩
    refine ⟨hle, ?_⟩
    have key : ∀ a ∈ Set.Icc s t, a = s ∨ a = t := by
      intro a ha
      by_cases hex : ∃ d, a d ≠ s d
      · obtain ⟨d, hd⟩ := hex
        right
        funext e
        by_contra he
        have hsd : s d ≠ t d := by
          intro h
          exact hd (le_antisymm (le_of_le_of_eq (ha.2 d) h.symm) (ha.1 d))
        have hse : s e ≠ t e := by
          intro h
          exact he (le_antisymm (ha.2 e) (le_of_eq_of_le h.symm (ha.1 e)))
        have hde : d = e := hone d e hsd hse
        rw [← hde] at he
        revert hd he hsd
        cases a d <;> cases s d <;> cases t d <;> decide
      · left
        funext d
        by_contra hd
        exact hex ⟨d, hd⟩
    intro a ha b hb hab
    rcases key a ha with ha' | ha' <;> rcases key b hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · left
      rw [ha', hb']
      exact hle
    · right
      rw [ha', hb']
      exact hle
    · exact absurd (ha'.trans hb'.symm) hab

/-- Under B02's second sentence the patterns the states hold are all the patterns between. -/
theorem the_sides_held_hold_all_between {X D : Type*} [Fintype D] (reads : D → X → Bool)
    (hheld : APFB02.EveryCombinationHeld reads) : HoldsAllBetween (APFB02.sidesHeld reads) :=
  fun _ _ p _ _ => APFB02.every_pattern_of_sides_is_held reads hheld p

/-- At one context, on the cone means holds no less and gains at most one side. -/
theorem on_the_cone_at_one_context_iff {X D : Type*} [DecidableEq D] (reads : D → X → Bool)
    (x y : X) :
    OnCone (APFB02.sidesHeld reads x) (APFB02.sidesHeld reads y) ↔
      APFB02.sidesHeld reads x ≤ APFB02.sidesHeld reads y ∧
      ∀ d d' : D, reads d x ≠ reads d y → reads d' x ≠ reads d' y → d = d' :=
  pattern_onCone_iff _ _

theorem one_side_is_on_the_cone_of_none {D : Type*} [DecidableEq D] (d : D) :
    OnCone (APFB02.noSides D) (APFB02.oneSide d) := by
  rw [pattern_onCone_iff]
  constructor
  · intro e
    exact Bool.false_le _
  · intro a b ha hb
    have ha' : a = d := by
      by_contra h
      apply ha
      simp [APFB02.noSides, APFB02.oneSide, h]
    have hb' : b = d := by
      by_contra h
      apply hb
      simp [APFB02.noSides, APFB02.oneSide, h]
    rw [ha', hb']

theorem two_single_sides_are_not_ordered {D : Type*} [DecidableEq D] (a b : D) (hab : a ≠ b) :
    ¬ (APFB02.oneSide a ≤ APFB02.oneSide b) := by
  intro h
  have h' := h a
  simp [APFB02.oneSide, hab] at h'
  exact not_true_le_false h'

/-- A context of three or more distinctions fills no order with two ways. -/
theorem a_context_of_three_fills_no_two_way_world {D α β : Type*} [DecidableEq D]
    [LinearOrder α] [LinearOrder β] (d₁ d₂ d₃ : D) (h12 : d₁ ≠ d₂) (h13 : d₁ ≠ d₃)
    (h23 : d₂ ≠ d₃) (e : (D → Bool) ↪o α × β) : ¬ HoldsAllBetween e := by
  intro hall
  have c1 := (onCone_placed_iff e hall _ _).mpr (one_side_is_on_the_cone_of_none d₁)
  have c2 := (onCone_placed_iff e hall _ _).mpr (one_side_is_on_the_cone_of_none d₂)
  have c3 := (onCone_placed_iff e hall _ _).mpr (one_side_is_on_the_cone_of_none d₃)
  rcases APFPaper6.TwoWayWorld.two_of_three_on_a_cone_are_ordered _ _ _ _ c1 c2 c3 with
    (h | h) | (h | h) | (h | h)
  · exact two_single_sides_are_not_ordered d₁ d₂ h12 (e.le_iff_le.mp h)
  · exact two_single_sides_are_not_ordered d₂ d₁ h12.symm (e.le_iff_le.mp h)
  · exact two_single_sides_are_not_ordered d₁ d₃ h13 (e.le_iff_le.mp h)
  · exact two_single_sides_are_not_ordered d₃ d₁ h13.symm (e.le_iff_le.mp h)
  · exact two_single_sides_are_not_ordered d₂ d₃ h23 (e.le_iff_le.mp h)
  · exact two_single_sides_are_not_ordered d₃ d₂ h23.symm (e.le_iff_le.mp h)

/-- A context of exactly two distinctions does fill an order with two ways. -/
theorem a_context_of_two_fills_a_two_way_world {D : Type*} [DecidableEq D] (d₁ d₂ : D)
    (hne : d₁ ≠ d₂) (hall : ∀ d : D, d = d₁ ∨ d = d₂) :
    ∃ e : (D → Bool) ↪o Bool × Bool, HoldsAllBetween e := by
  have hf : ∀ s t : D → Bool, ((s d₁, s d₂) : Bool × Bool) ≤ (t d₁, t d₂) ↔ s ≤ t := by
    intro s t
    constructor
    · intro h d
      rcases hall d with hd | hd
      · rw [hd]
        exact (Prod.le_def.mp h).1
      · rw [hd]
        exact (Prod.le_def.mp h).2
    · intro h
      exact Prod.le_def.mpr ⟨h d₁, h d₂⟩
  refine ⟨OrderEmbedding.ofMapLEIff (fun s : D → Bool => (s d₁, s d₂)) hf, ?_⟩
  intro _ _ p _ _
  refine ⟨fun d => if d = d₁ then p.1 else p.2, ?_⟩
  show ((if d₁ = d₁ then p.1 else p.2, if d₂ = d₁ then p.1 else p.2) : Bool × Bool) = p
  simp [hne.symm]

end APFPaper6.OneContext
