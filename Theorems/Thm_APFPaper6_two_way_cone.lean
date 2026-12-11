/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_two_way_cone
title: In an order with two ways the cone is "one way only"; of three records on a cone two are ordered; a gap puts a slower step on the cone; on a grid the records between are counted by the two gains, every route has the same number of single steps, and a clock that reads the cells between counts most on the straight route
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 04247782c2f7635260279596050e2a69a70cac31349fe2068608933a8be51efc), kept in Old/ as
 Thm_APFPaper6_two_way_cone_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED BYTES
 ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
source: Def_APFPaper6_OrderCone, Def_APFPaper6_TwoWayWorld, Thm_APFPaper6_cone_from_the_order. The author,
 2026-11-18 23:14 to 23:24 PST. Paper 3 v3.23:1693 ("Each selection event adds one step to that order") and
 1578-1586 ("nothing pays rent"). Paper 9 v3.8:353-366 and 2090, as read in
 MEMO_pullbacks_pass78_time_and_paper_9_under_the_narrow_floor_2026-11-16: the order of records, the time
 orientation of the cone and the proper-time tick are kept apart there, the last "a representation
 dictionary, not yet a derivation".
consumes_inputs: none. The first three results are about any product of two linear orders. The rest are
 about the supplied grid.
statement: (onCone_iff_one_way) in a product of two linear orders, y is on the cone of x exactly when x is
 before y and one of the two ways has not moved. (insideCone_iff_both_ways) inside exactly when both have.
 (two_of_three_on_a_cone_are_ordered) of any three records on the cone of one record, two are ordered.
 (a_gap_puts_a_slower_step_on_the_cone) two records of the grid a step along each way apart are not on the
 cone; taken alone, with the two records between left out, they are. (count_between) the records between x
 and y on the grid number the first gain plus one times the second gain plus one. (single_step_iff,
 single_step_counts_one, single_step_has_no_cells) a single step raises one way by one, counts one route
 step and has no cells. (routeSteps_add) route steps add over any record between, with no condition.
 (one_context_is_not_dense) some record has a next with nothing between.
 (sum_le_of_squares_eq_cells, straight_route_counts_most) if three clocks read numbers whose squares are the
 cells from x to z, from z to y and from x to y, the first two together read no more than the third.
 (a_cornered_route_counts_no_cells) from (0,0) to (1,1) by the corner (1,0): each leg has no cells, the
 straight stretch has one, and both count two route steps.
reading: the grid tests two readings of "time is a count". Counting one's own single steps gives the same
 number on every route between two records, so two clocks that part and meet again always agree: that is
 not what moving clocks do. Counting the cells between gives less on a bent route, which is. The first is
 the author's "refresh rate" taken as a tick; the grid speaks against it and for the second.
not_claimed: that a clock reads the cells between: that is SUPPLIED as a hypothesis of the two theorems on
 clocks and derived nowhere. That the world has two ways. Anything in more than one dimension of space: there
 the cone is not a product of ways and none of this applies.
-/
import Definitions.Def_APFPaper6_OrderCone
import Definitions.Def_APFPaper6_TwoWayWorld
import Theorems.Thm_APFPaper6_cone_from_the_order
import Mathlib.Order.Cover
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.TwoWayWorld

open APFPaper6.OrderCone

/-- With two ways, on the cone means one of them has not moved. -/
theorem onCone_iff_one_way {α β : Type*} [LinearOrder α] [LinearOrder β] (x y : α × β) :
    OnCone x y ↔ x ≤ y ∧ (x.1 = y.1 ∨ x.2 = y.2) := by
  constructor
  · rintro ⟨hle, hch⟩
    refine ⟨hle, ?_⟩
    by_contra hcon
    have h1 : x.1 ≠ y.1 := fun h => hcon (Or.inl h)
    have h2 : x.2 ≠ y.2 := fun h => hcon (Or.inr h)
    have hle1 : x.1 ≤ y.1 := hle.1
    have hle2 : x.2 ≤ y.2 := hle.2
    have hp : ((x.1, y.2) : α × β) ∈ Set.Icc x y :=
      ⟨Prod.le_def.mpr ⟨le_rfl, hle2⟩, Prod.le_def.mpr ⟨hle1, le_rfl⟩⟩
    have hq : ((y.1, x.2) : α × β) ∈ Set.Icc x y :=
      ⟨Prod.le_def.mpr ⟨hle1, le_rfl⟩, Prod.le_def.mpr ⟨le_rfl, hle2⟩⟩
    have hne : ((x.1, y.2) : α × β) ≠ (y.1, x.2) := fun h => h1 (Prod.ext_iff.mp h).1
    rcases hch hp hq hne with h | h
    · exact h2 (le_antisymm hle2 (Prod.le_def.mp h).2)
    · exact h1 (le_antisymm hle1 (Prod.le_def.mp h).1)
  · rintro ⟨hle, h | h⟩
    · refine ⟨hle, ?_⟩
      intro a ha b hb _
      have ha1 : a.1 = x.1 :=
        le_antisymm (le_of_le_of_eq (Prod.le_def.mp ha.2).1 h.symm) (Prod.le_def.mp ha.1).1
      have hb1 : b.1 = x.1 :=
        le_antisymm (le_of_le_of_eq (Prod.le_def.mp hb.2).1 h.symm) (Prod.le_def.mp hb.1).1
      rcases le_total a.2 b.2 with h2 | h2
      · exact Or.inl (Prod.le_def.mpr ⟨le_of_eq (ha1.trans hb1.symm), h2⟩)
      · exact Or.inr (Prod.le_def.mpr ⟨le_of_eq (hb1.trans ha1.symm), h2⟩)
    · refine ⟨hle, ?_⟩
      intro a ha b hb _
      have ha2 : a.2 = x.2 :=
        le_antisymm (le_of_le_of_eq (Prod.le_def.mp ha.2).2 h.symm) (Prod.le_def.mp ha.1).2
      have hb2 : b.2 = x.2 :=
        le_antisymm (le_of_le_of_eq (Prod.le_def.mp hb.2).2 h.symm) (Prod.le_def.mp hb.1).2
      rcases le_total a.1 b.1 with h1 | h1
      · exact Or.inl (Prod.le_def.mpr ⟨h1, le_of_eq (ha2.trans hb2.symm)⟩)
      · exact Or.inr (Prod.le_def.mpr ⟨h1, le_of_eq (hb2.trans ha2.symm)⟩)

/-- With two ways, inside the cone means both have moved. -/
theorem insideCone_iff_both_ways {α β : Type*} [LinearOrder α] [LinearOrder β] (x y : α × β) :
    InsideCone x y ↔ x.1 < y.1 ∧ x.2 < y.2 := by
  constructor
  · rintro ⟨hle, hn⟩
    have hno : ¬ (x.1 = y.1 ∨ x.2 = y.2) :=
      fun h => hn ((onCone_iff_one_way x y).mpr ⟨hle, h⟩).2
    exact ⟨lt_of_le_of_ne hle.1 (fun h => hno (Or.inl h)),
      lt_of_le_of_ne hle.2 (fun h => hno (Or.inr h))⟩
  · rintro ⟨h1, h2⟩
    have hle : x ≤ y := Prod.le_def.mpr ⟨h1.le, h2.le⟩
    refine ⟨hle, fun hch => ?_⟩
    rcases ((onCone_iff_one_way x y).mp ⟨hle, hch⟩).2 with h | h
    · exact h1.ne h
    · exact h2.ne h

/-- Of three records on the cone of one record, two are ordered: there are only two ways. -/
theorem two_of_three_on_a_cone_are_ordered {α β : Type*} [LinearOrder α] [LinearOrder β]
    (x p q r : α × β) (hp : OnCone x p) (hq : OnCone x q) (hr : OnCone x r) :
    (p ≤ q ∨ q ≤ p) ∨ (p ≤ r ∨ r ≤ p) ∨ (q ≤ r ∨ r ≤ q) := by
  have keyA : ∀ s t : α × β, x.1 = s.1 → x.1 = t.1 → s ≤ t ∨ t ≤ s := by
    intro s t h1 h2
    rcases le_total s.2 t.2 with h | h
    · exact Or.inl (Prod.le_def.mpr ⟨le_of_eq (h1.symm.trans h2), h⟩)
    · exact Or.inr (Prod.le_def.mpr ⟨le_of_eq (h2.symm.trans h1), h⟩)
  have keyB : ∀ s t : α × β, x.2 = s.2 → x.2 = t.2 → s ≤ t ∨ t ≤ s := by
    intro s t h1 h2
    rcases le_total s.1 t.1 with h | h
    · exact Or.inl (Prod.le_def.mpr ⟨h, le_of_eq (h1.symm.trans h2)⟩)
    · exact Or.inr (Prod.le_def.mpr ⟨h, le_of_eq (h2.symm.trans h1)⟩)
  rcases ((onCone_iff_one_way x p).mp hp).2 with a | a <;>
    rcases ((onCone_iff_one_way x q).mp hq).2 with b | b <;>
    rcases ((onCone_iff_one_way x r).mp hr).2 with c | c
  · exact Or.inl (keyA p q a b)
  · exact Or.inl (keyA p q a b)
  · exact Or.inr (Or.inl (keyA p r a c))
  · exact Or.inr (Or.inr (keyB q r b c))
  · exact Or.inr (Or.inr (keyA q r b c))
  · exact Or.inr (Or.inl (keyB p r a c))
  · exact Or.inl (keyB p q a b)
  · exact Or.inl (keyB p q a b)

/-- Two records a step along each way apart are not on the cone. Taken alone, with the two records
between them left out, they are. -/
theorem a_gap_puts_a_slower_step_on_the_cone :
    ¬ OnCone ((0, 0) : ℕ × ℕ) (1, 1) ∧
    ∃ e : Bool ↪o ℕ × ℕ, e false = (0, 0) ∧ e true = (1, 1) ∧ OnCone false true ∧
      ¬ HoldsAllBetween e := by
  have hnot : ¬ OnCone ((0, 0) : ℕ × ℕ) (1, 1) := by
    intro h
    rcases ((onCone_iff_one_way _ _).mp h).2 with h1 | h1
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  refine ⟨hnot, ?_⟩
  have hf : ∀ a b : Bool, (if a then ((1, 1) : ℕ × ℕ) else (0, 0)) ≤ (if b then (1, 1) else (0, 0))
      ↔ a ≤ b := by
    intro a b
    cases a <;> cases b <;> simp [Prod.le_def]
  have he : ∃ e : Bool ↪o ℕ × ℕ, e false = (0, 0) ∧ e true = (1, 1) :=
    ⟨OrderEmbedding.ofMapLEIff (fun a : Bool => if a then ((1, 1) : ℕ × ℕ) else (0, 0)) hf,
      rfl, rfl⟩
  obtain ⟨e, h0, h1⟩ := he
  refine ⟨e, h0, h1, onCone_of_linear (by decide), ?_⟩
  intro hall
  have hlo : e false ≤ ((1, 0) : ℕ × ℕ) := by
    rw [h0]
    exact Prod.le_def.mpr ⟨by decide, by decide⟩
  have hhi : ((1, 0) : ℕ × ℕ) ≤ e true := by
    rw [h1]
    exact Prod.le_def.mpr ⟨by decide, by decide⟩
  obtain ⟨z, hz⟩ := hall false true ((1, 0) : ℕ × ℕ) hlo hhi
  cases z
  · rw [h0] at hz
    exact absurd hz (by decide)
  · rw [h1] at hz
    exact absurd hz (by decide)

/-- The records between two records of the grid. -/
theorem count_between (x y : ℕ × ℕ) :
    (Finset.Icc x y).card = (y.1 + 1 - x.1) * (y.2 + 1 - x.2) := by
  rw [Finset.card_Icc_prod, Nat.card_Icc, Nat.card_Icc]

/-- A single step raises one way by one. -/
theorem single_step_iff (x y : ℕ × ℕ) :
    x ⋖ y ↔ (y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1)) := by
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  constructor
  · rintro ⟨hlt, hno⟩
    have hle : x1 ≤ y1 ∧ x2 ≤ y2 := Prod.le_def.mp hlt.le
    have hne : ¬ (x1 = y1 ∧ x2 = y2) := by
      rintro ⟨h1, h2⟩
      exact hlt.ne (by rw [h1, h2])
    by_cases h1 : x1 < y1
    · left
      have hc : ((x1, x2) : ℕ × ℕ) < (x1 + 1, x2) :=
        Prod.lt_iff.mpr (Or.inl ⟨Nat.lt_succ_self x1, le_rfl⟩)
      have hcy : ((x1 + 1, x2) : ℕ × ℕ) ≤ (y1, y2) := Prod.le_def.mpr ⟨h1, hle.2⟩
      have := hno hc
      rcases hcy.lt_or_eq with h | h
      · exact absurd h this
      · exact h.symm
    · right
      have hx1 : x1 = y1 := le_antisymm hle.1 (not_lt.mp h1)
      have h2 : x2 < y2 := lt_of_le_of_ne hle.2 (fun h => hne ⟨hx1, h⟩)
      have hc : ((x1, x2) : ℕ × ℕ) < (x1, x2 + 1) :=
        Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.lt_succ_self x2⟩)
      have hcy : ((x1, x2 + 1) : ℕ × ℕ) ≤ (y1, y2) := Prod.le_def.mpr ⟨hle.1, h2⟩
      have := hno hc
      rcases hcy.lt_or_eq with h | h
      · exact absurd h this
      · exact h.symm
  · rintro (h | h)
    · rw [h]
      refine ⟨Prod.lt_iff.mpr (Or.inl ⟨Nat.lt_succ_self x1, le_rfl⟩), ?_⟩
      rintro ⟨c1, c2⟩ hxc hcy
      have h1 := Prod.lt_iff.mp hxc
      have h2 := Prod.lt_iff.mp hcy
      simp only at h1 h2
      omega
    · rw [h]
      refine ⟨Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.lt_succ_self x2⟩), ?_⟩
      rintro ⟨c1, c2⟩ hxc hcy
      have h1 := Prod.lt_iff.mp hxc
      have h2 := Prod.lt_iff.mp hcy
      simp only at h1 h2
      omega

theorem single_step_counts_one (x y : ℕ × ℕ) (h : x ⋖ y) : routeSteps x y = 1 := by
  rcases (single_step_iff x y).mp h with h | h <;>
    · rw [h]
      simp only [routeSteps, gainA, gainB]
      push_cast
      ring

theorem single_step_has_no_cells (x y : ℕ × ℕ) (h : x ⋖ y) : cells x y = 0 := by
  rcases (single_step_iff x y).mp h with h | h <;>
    · rw [h]
      simp only [cells, gainA, gainB]
      push_cast
      ring

/-- Route steps add over any record between. No condition is needed. -/
theorem routeSteps_add (x z y : ℕ × ℕ) : routeSteps x z + routeSteps z y = routeSteps x y := by
  simp only [routeSteps, gainA, gainB]
  ring

/-- One context is not dense: a record has a next with nothing between. -/
theorem one_context_is_not_dense :
    ∃ x y : ℕ × ℕ, x < y ∧ ¬ ∃ z : ℕ × ℕ, x < z ∧ z < y := by
  have h : ((0, 0) : ℕ × ℕ) ⋖ (1, 0) := (single_step_iff _ _).mpr (Or.inl rfl)
  exact ⟨(0, 0), (1, 0), h.lt, fun ⟨z, hz1, hz2⟩ => h.2 hz1 hz2⟩

/-- If three clocks read numbers whose squares are the cells of two legs and of the straight stretch,
the two legs together read no more than the straight stretch. -/
theorem sum_le_of_squares_eq_cells (a b c d s t r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) (hs2 : s ^ 2 = a * b) (ht2 : t ^ 2 = c * d)
    (hr2 : r ^ 2 = (a + c) * (b + d)) : s + t ≤ r := by
  have hm : 0 ≤ a * d := mul_nonneg ha hd
  have hn : 0 ≤ c * b := mul_nonneg hc hb
  have hst : 0 ≤ s * t := mul_nonneg hs ht
  have hprod : (s * t) ^ 2 = (a * d) * (c * b) := by
    calc (s * t) ^ 2 = s ^ 2 * t ^ 2 := by ring
      _ = (a * b) * (c * d) := by rw [hs2, ht2]
      _ = (a * d) * (c * b) := by ring
  have h2st : 2 * (s * t) ≤ a * d + c * b := by
    by_contra hcon
    have hlt : a * d + c * b < 2 * (s * t) := not_le.mp hcon
    have hsq : (a * d + c * b) ^ 2 < (2 * (s * t)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (a * d - c * b)]
  have hsum : (s + t) ^ 2 ≤ r ^ 2 := by
    rw [hr2]
    nlinarith
  by_contra hcon
  have hlt : r < s + t := not_le.mp hcon
  nlinarith

/-- On the grid: a clock that reads the cells between counts most on the straight route. -/
theorem straight_route_counts_most (x z y : ℕ × ℕ) (hxz : x ≤ z) (hzy : z ≤ y) (s t r : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) (hs2 : s ^ 2 = ((cells x z : ℤ) : ℝ))
    (ht2 : t ^ 2 = ((cells z y : ℤ) : ℝ)) (hr2 : r ^ 2 = ((cells x y : ℤ) : ℝ)) : s + t ≤ r := by
  have h1 : x.1 ≤ z.1 := (Prod.le_def.mp hxz).1
  have h2 : x.2 ≤ z.2 := (Prod.le_def.mp hxz).2
  have h3 : z.1 ≤ y.1 := (Prod.le_def.mp hzy).1
  have h4 : z.2 ≤ y.2 := (Prod.le_def.mp hzy).2
  have ha : (0 : ℝ) ≤ ((z.1 : ℝ) - (x.1 : ℝ)) := sub_nonneg.mpr (by exact_mod_cast h1)
  have hb : (0 : ℝ) ≤ ((z.2 : ℝ) - (x.2 : ℝ)) := sub_nonneg.mpr (by exact_mod_cast h2)
  have hc : (0 : ℝ) ≤ ((y.1 : ℝ) - (z.1 : ℝ)) := sub_nonneg.mpr (by exact_mod_cast h3)
  have hd : (0 : ℝ) ≤ ((y.2 : ℝ) - (z.2 : ℝ)) := sub_nonneg.mpr (by exact_mod_cast h4)
  refine sum_le_of_squares_eq_cells _ _ _ _ s t r ha hb hc hd hs ht hr ?_ ?_ ?_
  · rw [hs2]
    simp only [cells, gainA, gainB]
    push_cast
    ring
  · rw [ht2]
    simp only [cells, gainA, gainB]
    push_cast
    ring
  · rw [hr2]
    simp only [cells, gainA, gainB]
    push_cast
    ring

/-- From (0,0) to (1,1) by the corner (1,0): each leg has no cells, the straight stretch has one,
and both count two route steps. -/
theorem a_cornered_route_counts_no_cells :
    cells (0, 0) (1, 0) = 0 ∧ cells (1, 0) (1, 1) = 0 ∧ cells (0, 0) (1, 1) = 1 ∧
    routeSteps (0, 0) (1, 0) + routeSteps (1, 0) (1, 1) = 2 ∧ routeSteps (0, 0) (1, 1) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [cells, routeSteps, gainA, gainB]

end APFPaper6.TwoWayWorld
