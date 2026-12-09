/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_cone_from_the_order
title: Read from the order alone, a single step is always on the cone, a lone line of records has no inside, a placing can only take records off the cone unless it holds everything between, and every symmetry of the order carries cones to cones
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 47d808228dfe0a0aebb259707afe6d48432c6e80c296384336cefd3612499c0c), kept in Old/ as
 Thm_APFPaper6_cone_from_the_order_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 1 module of the two seats
 and the repository. None of them is a declared-input module (a module named Def_APF_B.._DeclaredInput..), so
 its code uses no declared form of an input and none of B03 or B05.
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
source: Def_APFPaper6_OrderCone. The author, 2026-11-18 23:14 to 23:24 PST (quoted there). Paper 6
 v3.20:536-552. Codebank apf/extensions.py, check_L_HKM_causal_geometry.
consumes_inputs: none. Every statement is about an arbitrary partial order.
statement: (onCone_refl) a record is on its own cone. (onCone_or_insideCone, not_onCone_and_insideCone) a
 later record is on the cone or inside it, never both. (onCone_of_part) a part of a stretch on the cone is on
 the cone. (onCone_of_covBy) if nothing is between x and y, y is on the cone of x. (onCone_of_linear) where
 every two records are ordered, every later record is on the cone. (onCone_of_onCone_placed) if two placed
 records are on the cone in the larger order, they are on the cone in the smaller.
 (onCone_placed_iff, insideCone_placed_iff) if the placing holds everything between, the two orders read the
 same cone. (orderIso_onCone_iff, orderIso_insideCone_iff) a symmetry of an order carries the cone of each
 record onto the cone of its image.
reading: three things follow for the author's idea with no model at all. First, the cone needs no observer:
 two observers through one record read the same cone because the cone is a fact about the order. Second, at
 the floor everything is on the cone: a single step cannot be told from light. "Slower than light" needs two
 unordered records between, so it needs a second way. Third, leaving out records can only put more on the
 cone, never less; holding everything between is what makes the order-read cone the true one. That is the
 exact place of the author's "density".
not_claimed: that the order of records is the order of cause; that any order of records on file has more
 than one way; any speed, number or metric; Lorentz invariance of any world.
-/
import Definitions.Def_APFPaper6_OrderCone
import Mathlib.Order.Cover
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Interval.Set.Basic

set_option autoImplicit false
namespace APFPaper6.OrderCone

variable {E F : Type*} [PartialOrder E] [PartialOrder F]

theorem onCone_refl (x : E) : OnCone x x := by
  refine ⟨le_rfl, ?_⟩
  intro a ha b hb hab
  have h1 : a = x := le_antisymm ha.2 ha.1
  have h2 : b = x := le_antisymm hb.2 hb.1
  exact absurd (h1.trans h2.symm) hab

theorem onCone_or_insideCone {x y : E} (h : x ≤ y) : OnCone x y ∨ InsideCone x y := by
  by_cases hc : IsChain (· ≤ ·) (Set.Icc x y)
  · exact Or.inl ⟨h, hc⟩
  · exact Or.inr ⟨h, hc⟩

theorem not_onCone_and_insideCone (x y : E) : ¬ (OnCone x y ∧ InsideCone x y) :=
  fun h => h.2.2 h.1.2

/-- A part of a stretch on the cone is on the cone. -/
theorem onCone_of_part {x y a b : E} (h : OnCone x y) (hxa : x ≤ a) (hab : a ≤ b) (hby : b ≤ y) :
    OnCone a b :=
  ⟨hab, h.2.mono (Set.Icc_subset_Icc hxa hby)⟩

/-- A single step is on the cone. -/
theorem onCone_of_covBy {x y : E} (h : x ⋖ y) : OnCone x y := by
  refine ⟨h.le, ?_⟩
  have key : ∀ c ∈ Set.Icc x y, c = x ∨ c = y := by
    intro c hc
    by_cases hcx : c = x
    · exact Or.inl hcx
    · right
      by_contra hcy
      exact h.2 (lt_of_le_of_ne hc.1 (Ne.symm hcx)) (lt_of_le_of_ne hc.2 hcy)
  intro a ha b hb hab
  rcases key a ha with ha' | ha' <;> rcases key b hb with hb' | hb'
  · exact absurd (ha'.trans hb'.symm) hab
  · left
    rw [ha', hb']
    exact h.le
  · right
    rw [ha', hb']
    exact h.le
  · exact absurd (ha'.trans hb'.symm) hab

/-- Where every two records are ordered, every later record is on the cone. -/
theorem onCone_of_linear {L : Type*} [LinearOrder L] {x y : L} (h : x ≤ y) : OnCone x y :=
  ⟨h, fun a _ b _ _ => le_total a b⟩

/-- On the cone in the larger order, so on the cone in the smaller. -/
theorem onCone_of_onCone_placed (e : E ↪o F) {x y : E} (h : OnCone (e x) (e y)) : OnCone x y := by
  refine ⟨e.le_iff_le.mp h.1, ?_⟩
  intro a ha b hb hab
  have ha' : e a ∈ Set.Icc (e x) (e y) := ⟨e.le_iff_le.mpr ha.1, e.le_iff_le.mpr ha.2⟩
  have hb' : e b ∈ Set.Icc (e x) (e y) := ⟨e.le_iff_le.mpr hb.1, e.le_iff_le.mpr hb.2⟩
  have hne : e a ≠ e b := fun hab' => hab (e.injective hab')
  rcases h.2 ha' hb' hne with h1 | h1
  · exact Or.inl (e.le_iff_le.mp h1)
  · exact Or.inr (e.le_iff_le.mp h1)

/-- If the placing holds everything between, the two orders read the same cone. -/
theorem onCone_placed_iff (e : E ↪o F) (hall : HoldsAllBetween e) (x y : E) :
    OnCone (e x) (e y) ↔ OnCone x y := by
  refine ⟨onCone_of_onCone_placed e, ?_⟩
  rintro ⟨hle, hch⟩
  refine ⟨e.le_iff_le.mpr hle, ?_⟩
  intro p hp q hq hpq
  obtain ⟨a, ha⟩ := hall x y p hp.1 hp.2
  obtain ⟨b, hb⟩ := hall x y q hq.1 hq.2
  have ha' : a ∈ Set.Icc x y :=
    ⟨e.le_iff_le.mp (ha ▸ hp.1), e.le_iff_le.mp (ha ▸ hp.2)⟩
  have hb' : b ∈ Set.Icc x y :=
    ⟨e.le_iff_le.mp (hb ▸ hq.1), e.le_iff_le.mp (hb ▸ hq.2)⟩
  have hne : a ≠ b := by
    intro hab
    apply hpq
    rw [← ha, ← hb, hab]
  rcases hch ha' hb' hne with h1 | h1
  · left
    rw [← ha, ← hb]
    exact e.le_iff_le.mpr h1
  · right
    rw [← ha, ← hb]
    exact e.le_iff_le.mpr h1

theorem insideCone_placed_iff (e : E ↪o F) (hall : HoldsAllBetween e) (x y : E) :
    InsideCone (e x) (e y) ↔ InsideCone x y := by
  constructor
  · rintro ⟨hle, hn⟩
    exact ⟨e.le_iff_le.mp hle,
      fun hch => hn ((onCone_placed_iff e hall x y).mpr ⟨e.le_iff_le.mp hle, hch⟩).2⟩
  · rintro ⟨hle, hn⟩
    exact ⟨e.le_iff_le.mpr hle,
      fun hch => hn (onCone_of_onCone_placed e ⟨e.le_iff_le.mpr hle, hch⟩).2⟩

/-- A symmetry of an order carries cones to cones. -/
theorem orderIso_onCone_iff (f : E ≃o F) (x y : E) : OnCone (f x) (f y) ↔ OnCone x y :=
  onCone_placed_iff f.toOrderEmbedding (fun _ _ p _ _ => ⟨f.symm p, f.apply_symm_apply p⟩) x y

theorem orderIso_insideCone_iff (f : E ≃o F) (x y : E) :
    InsideCone (f x) (f y) ↔ InsideCone x y :=
  insideCone_placed_iff f.toOrderEmbedding (fun _ _ p _ _ => ⟨f.symm p, f.apply_symm_apply p⟩) x y

end APFPaper6.OrderCone
