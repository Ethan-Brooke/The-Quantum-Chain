/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_boosts_live_in_the_family
title: In the supplied two-way world a boost is a symmetry of the family of finer contexts and of no one context, and so is denseness
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 d2d743586e70e2f296b2a1624b53fd5ab131387773101e7e81821240a6f3ebb4), kept in Old/ as
 Thm_APFPaper6_boosts_live_in_the_family_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE
 RESTATED BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 4 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05.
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
source: Def_APFPaper6_TwoWayWorld, Def_APFPaper6_OrderCone, Thm_APFPaper6_cone_from_the_order,
 Thm_APFPaper6_two_way_cone. The author's rulings of 2026-11-18 15:17 HST (a context has finitely many held
 states, and a continuum comes only through a family of finer resolutions) and 15:39 HST (such a family is
 more contexts joined by ways between them). The author, 2026-11-18 23:20 PST ("moving observers get the
 same c is special relativity") and 23:21 PST ("yes, density is going to fall out of this").
consumes_inputs: none. The two-way world and its family are SUPPLIED.
statement: (stretch_carries_cones_to_cones) every stretch of the two ways of the family carries the cone of
 each record onto the cone of its image. (any_straight_line_to_any_other) for any two straight lines of
 records through the first record, some symmetry of the family's order carries the one onto the other and
 cones onto cones. (cellsQ_stretch, a_boost_keeps_the_cells) a stretch multiplies the cells between two
 records by the product of its two factors; where that product is one, it keeps them.
 (the_family_is_dense) between any two ordered records of the family lies a third.
 (a_finer_context_holds_a_record_between) between two ordered records of a context, the context twice as
 fine holds a record. (finer_is_the_same_place, place_le_iff, place_onCone_iff, finer_onCone_iff) a record
 keeps its place, the order and the cone when its context is made finer.
 (a_symmetry_of_one_context_keeps_single_steps, no_symmetry_of_one_context_stretches_a_way) a symmetry of
 the order of one context carries single steps to single steps, so none doubles a way.
 (the_family_has_a_boost_no_context_has) the family has a symmetry that fixes the first record, doubles the
 first way, keeps the cells and carries cones to cones.
 (a_boost_carries_a_context_into_a_finer_one, and_not_into_itself) that symmetry carries every record of the
 coarsest context to a record of the context twice as fine, and carries one of them to no record of the
 coarsest.
reading: in this world "no observer is preferred" and "between any two records there is a third" are the
 same kind of fact, and neither is true at one context. Both are true of the family. That is how the
 author's two remarks sit with his ruling that a context is finite: a boost is a way between contexts.
 The cone needs neither: it is read at each context and is the same at every fineness.
not_claimed: that the framework's family of contexts is this one; that its ways between contexts include
 these stretches; anything in more than one dimension of space; any declared form.
-/
import Definitions.Def_APFPaper6_OrderCone
import Definitions.Def_APFPaper6_TwoWayWorld
import Theorems.Thm_APFPaper6_cone_from_the_order
import Theorems.Thm_APFPaper6_two_way_cone
import Mathlib.Order.Cover
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TwoWayWorld

open APFPaper6.OrderCone

theorem stretch_carries_cones_to_cones (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (x y : ℚ × ℚ) :
    OnCone (stretch a b x) (stretch a b y) ↔ OnCone x y :=
  orderIso_onCone_iff (stretchIso a b ha hb) x y

/-- No straight line of records through the first record is singled out by the order of the family. -/
theorem any_straight_line_to_any_other (a b c d : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) :
    ∃ f : ℚ × ℚ ≃o ℚ × ℚ, (∀ t : ℚ, f (a * t, b * t) = (c * t, d * t)) ∧
      ∀ x y : ℚ × ℚ, OnCone (f x) (f y) ↔ OnCone x y := by
  refine ⟨stretchIso (c / a) (d / b) (div_pos hc ha) (div_pos hd hb), ?_,
    fun x y => orderIso_onCone_iff _ x y⟩
  intro t
  show stretch (c / a) (d / b) (a * t, b * t) = (c * t, d * t)
  have h1 : c / a * (a * t) = c * t := by
    field_simp
  have h2 : d / b * (b * t) = d * t := by
    field_simp
  simp only [stretch, h1, h2]

theorem cellsQ_stretch (a b : ℚ) (x y : ℚ × ℚ) :
    cellsQ (stretch a b x) (stretch a b y) = a * b * cellsQ x y := by
  simp only [cellsQ, stretch]
  ring

theorem a_boost_keeps_the_cells (a b : ℚ) (hab : a * b = 1) (x y : ℚ × ℚ) :
    cellsQ (stretch a b x) (stretch a b y) = cellsQ x y := by
  rw [cellsQ_stretch, hab, one_mul]

theorem the_family_is_dense (x y : ℚ × ℚ) (h : x < y) : ∃ z : ℚ × ℚ, x < z ∧ z < y :=
  exists_between h

/-- Between two ordered records of a context, the context twice as fine holds a record. -/
theorem a_finer_context_holds_a_record_between (p q : ℕ × ℕ) (h : p < q) :
    finer 2 p < ((p.1 + q.1, p.2 + q.2) : ℕ × ℕ) ∧
      ((p.1 + q.1, p.2 + q.2) : ℕ × ℕ) < finer 2 q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  have h' := Prod.lt_iff.mp h
  simp only at h'
  constructor
  · rw [Prod.lt_iff]
    simp only [finer]
    omega
  · rw [Prod.lt_iff]
    simp only [finer]
    omega

theorem finer_is_the_same_place (n k : ℕ) (hn : 0 < n) (hk : 0 < k) (p : ℕ × ℕ) :
    place (n * k) (finer k p) = place n p := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have h1 : ((k * p.1 : ℕ) : ℚ) / ((n * k : ℕ) : ℚ) = (p.1 : ℚ) / (n : ℚ) := by
    push_cast
    field_simp
  have h2 : ((k * p.2 : ℕ) : ℚ) / ((n * k : ℕ) : ℚ) = (p.2 : ℚ) / (n : ℚ) := by
    push_cast
    field_simp
  simp only [place, finer, h1, h2]

theorem place_le_iff (n : ℕ) (hn : 0 < n) (p q : ℕ × ℕ) : place n p ≤ place n q ↔ p ≤ q := by
  have hn' : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  rw [Prod.le_def, Prod.le_def]
  simp only [place]
  rw [div_le_div_iff_of_pos_right hn', div_le_div_iff_of_pos_right hn', Nat.cast_le, Nat.cast_le]

theorem place_onCone_iff (n : ℕ) (hn : 0 < n) (p q : ℕ × ℕ) :
    OnCone (place n p) (place n q) ↔ OnCone p q := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [onCone_iff_one_way, onCone_iff_one_way, place_le_iff n hn]
  simp only [place]
  rw [div_left_inj' hn', div_left_inj' hn', Nat.cast_inj, Nat.cast_inj]

theorem finer_onCone_iff (k : ℕ) (hk : 0 < k) (p q : ℕ × ℕ) :
    OnCone (finer k p) (finer k q) ↔ OnCone p q := by
  rw [onCone_iff_one_way, onCone_iff_one_way, Prod.le_def, Prod.le_def]
  simp only [finer]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨Nat.le_of_mul_le_mul_left h1 hk, Nat.le_of_mul_le_mul_left h2 hk⟩, ?_⟩
    rcases h3 with h | h
    · exact Or.inl (Nat.eq_of_mul_eq_mul_left hk h)
    · exact Or.inr (Nat.eq_of_mul_eq_mul_left hk h)
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨Nat.mul_le_mul_left k h1, Nat.mul_le_mul_left k h2⟩, ?_⟩
    rcases h3 with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])

theorem a_symmetry_of_one_context_keeps_single_steps (f : ℕ × ℕ ≃o ℕ × ℕ) (x y : ℕ × ℕ) :
    f x ⋖ f y ↔ x ⋖ y :=
  apply_covBy_apply_iff f

/-- No symmetry of the order of one context doubles a way. -/
theorem no_symmetry_of_one_context_stretches_a_way :
    ¬ ∃ f : ℕ × ℕ ≃o ℕ × ℕ, f (0, 0) = (0, 0) ∧ f (1, 0) = (2, 0) := by
  rintro ⟨f, h0, h1⟩
  have hstep : ((0, 0) : ℕ × ℕ) ⋖ (1, 0) := (single_step_iff _ _).mpr (Or.inl rfl)
  have h := (apply_covBy_apply_iff f).mpr hstep
  rw [h0, h1] at h
  rcases (single_step_iff _ _).mp h with h' | h'
  · exact absurd h' (by decide)
  · exact absurd h' (by decide)

/-- The family has a symmetry that fixes the first record, doubles the first way, keeps the cells and
carries cones to cones. -/
theorem the_family_has_a_boost_no_context_has :
    ∃ f : ℚ × ℚ ≃o ℚ × ℚ, f (0, 0) = (0, 0) ∧ f (1, 0) = (2, 0) ∧
      (∀ x y : ℚ × ℚ, cellsQ (f x) (f y) = cellsQ x y) ∧
      ∀ x y : ℚ × ℚ, OnCone (f x) (f y) ↔ OnCone x y := by
  refine ⟨stretchIso 2 (1 / 2) (by norm_num) (by norm_num), ?_, ?_, ?_,
    fun x y => orderIso_onCone_iff _ x y⟩
  · show stretch 2 (1 / 2) (0, 0) = (0, 0)
    simp [stretch]
  · show stretch 2 (1 / 2) (1, 0) = (2, 0)
    simp [stretch]
  · intro x y
    exact a_boost_keeps_the_cells 2 (1 / 2) (by norm_num) x y

/-- That boost carries every record of the coarsest context to a record of the context twice as
fine. -/
theorem a_boost_carries_a_context_into_a_finer_one (p : ℕ × ℕ) :
    stretch 2 (1 / 2) (place 1 p) = place 2 (4 * p.1, p.2) := by
  have h1 : (2 : ℚ) * ((p.1 : ℚ) / ((1 : ℕ) : ℚ)) = ((4 * p.1 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by
    push_cast
    ring
  have h2 : (1 / 2 : ℚ) * ((p.2 : ℚ) / ((1 : ℕ) : ℚ)) = (p.2 : ℚ) / ((2 : ℕ) : ℚ) := by
    push_cast
    ring
  simp only [stretch, place, h1, h2]

/-- And it carries one of them to no record of the coarsest context. -/
theorem and_not_into_itself (q : ℕ × ℕ) : stretch 2 (1 / 2) (place 1 (0, 1)) ≠ place 1 q := by
  intro h
  have h2 := (Prod.ext_iff.mp h).2
  simp only [stretch, place] at h2
  have h3 : (2 : ℚ) * (q.2 : ℚ) = 1 := by
    push_cast at h2
    linarith
  have h4 : 2 * q.2 = 1 := by exact_mod_cast h3
  omega

end APFPaper6.TwoWayWorld
