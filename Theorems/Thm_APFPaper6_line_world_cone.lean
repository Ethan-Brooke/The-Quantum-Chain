/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-18; not gated, not reviewed)
name: APFPaper6_line_world_cone
title: On a line of contexts where a way carries one context a record, the order of records alone picks out that rate as its cone from two records on; at one record it cannot tell waiting from moving; and a clock that reads the interval reads less when carried out and back
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 d7fc482793ac1fd6591534267bd9f5c15c74c4081a37fb1fc25c9b40ad41512d), kept in Old/ as
 Thm_APFPaper6_line_world_cone_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
 BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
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
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 5 modules of the two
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
source: Def_APFPaper6_LineWorld, Def_APFPaper6_OrderCone, Thm_APFPaper6_cone_from_the_order,
 Thm_APFPaper6_two_way_cone. The author, 2026-11-18 23:14 PST ("its an artifact of the refresh rate of
 distinction - its C") and 23:20 PST ("moving observers get the same c is special relativity"). Paper 3
 v3.23:1693; Paper 6 v3.20:536-552.
consumes_inputs: none. The line world is SUPPLIED.
statement: (toTwoWay_le_iff) the line world's order is the order of two ways. (line_onCone_iff) y is on the
 cone of x exactly when x is before y and either y is as many contexts away as it is records later, to one
 side or the other, or y is at most one record later. (line_cone_is_the_hops_from_two_records_on) from two
 records later on, the cone is exactly the records reached at one context a record.
 (waiting_one_record_is_on_the_cone, waiting_two_records_is_inside) the next record of the same context is
 on the cone; the one after is inside. (toTwoWay_does_not_hold_all_between,
 waiting_is_on_the_cone_for_want_of_a_record_between) the line's records do not fill the grid of its two
 ways, and that is why waiting one record reads as on the cone. (interval_eq_cells, interval_nonneg_of_le,
 interval_zero_iff_on_the_hops) the interval is the cells of the two ways, is not negative between ordered
 records, and is nothing exactly on the hops. (records_later_add) the records later add over any record
 between. (moving_clock_reads_less) if three clocks read numbers whose squares are the intervals of two legs
 and of the straight stretch, the two legs together read no more. (out_three_contexts_and_back) out three
 contexts in five records and back in five: each leg has interval 16, the stay has interval 100, so the
 carried clock reads 8 where the one that stays reads 10; the records later are ten on both routes.
reading: this is the author's sentence as data, and it does what he said in one respect: the rate at which a
 way carries is not a speed laid over the order, it is the edge of the order, and any observer reading
 which records are before which finds the same edge. The floor shows as one record: nearer than that the
 order cannot tell waiting from moving. The rate itself is put in by hand, and so is the choice that a
 clock reads the interval. Counting records later, the "refresh" count, gives ten on both routes.
not_claimed: that the rate is derived; that a clock reads the interval; that the contexts of the framework
 stand on a line or make records at one rate; more than one dimension of space; any declared form.
-/
import Definitions.Def_APFPaper6_OrderCone
import Definitions.Def_APFPaper6_LineWorld
import Theorems.Thm_APFPaper6_cone_from_the_order
import Theorems.Thm_APFPaper6_two_way_cone
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace APFPaper6.LineWorld

open APFPaper6.OrderCone

theorem le_iff (x y : LineRecord) :
    x ≤ y ↔ x.ctx - y.ctx ≤ y.count - x.count ∧ y.ctx - x.ctx ≤ y.count - x.count :=
  Iff.rfl

/-- The line world's order is the order of two ways. -/
theorem toTwoWay_le_iff (x y : LineRecord) : toTwoWay x ≤ toTwoWay y ↔ x ≤ y := by
  rw [le_iff, Prod.le_def]
  simp only [toTwoWay]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem line_onCone_iff (x y : LineRecord) :
    OnCone x y ↔ x ≤ y ∧ (y.ctx - x.ctx = y.count - x.count ∨
      x.ctx - y.ctx = y.count - x.count ∨ y.count - x.count ≤ 1) := by
  constructor
  · rintro ⟨hle, hch⟩
    refine ⟨hle, ?_⟩
    by_contra hcon
    have hA : y.ctx - x.ctx ≠ y.count - x.count := fun h => hcon (Or.inl h)
    have hB : x.ctx - y.ctx ≠ y.count - x.count := fun h => hcon (Or.inr (Or.inl h))
    have hC : ¬ y.count - x.count ≤ 1 := fun h => hcon (Or.inr (Or.inr h))
    obtain ⟨h1, h2⟩ := (le_iff x y).mp hle
    have hb : (⟨x.count + 1, x.ctx⟩ : LineRecord) ∈ Set.Icc x y := by
      constructor
      · rw [le_iff]
        dsimp only
        constructor <;> omega
      · rw [le_iff]
        dsimp only
        constructor <;> omega
    by_cases hpos : 0 ≤ y.ctx - x.ctx
    · have ha : (⟨x.count + 1, x.ctx + 1⟩ : LineRecord) ∈ Set.Icc x y := by
        constructor
        · rw [le_iff]
          dsimp only
          constructor <;> omega
        · rw [le_iff]
          dsimp only
          constructor <;> omega
      have hne : (⟨x.count + 1, x.ctx + 1⟩ : LineRecord) ≠ ⟨x.count + 1, x.ctx⟩ := by
        intro h
        have h' := congrArg LineRecord.ctx h
        dsimp only at h'
        omega
      rcases hch ha hb hne with h | h
      · rw [le_iff] at h
        dsimp only at h
        omega
      · rw [le_iff] at h
        dsimp only at h
        omega
    · have ha : (⟨x.count + 1, x.ctx - 1⟩ : LineRecord) ∈ Set.Icc x y := by
        constructor
        · rw [le_iff]
          dsimp only
          constructor <;> omega
        · rw [le_iff]
          dsimp only
          constructor <;> omega
      have hne : (⟨x.count + 1, x.ctx - 1⟩ : LineRecord) ≠ ⟨x.count + 1, x.ctx⟩ := by
        intro h
        have h' := congrArg LineRecord.ctx h
        dsimp only at h'
        omega
      rcases hch ha hb hne with h | h
      · rw [le_iff] at h
        dsimp only at h
        omega
      · rw [le_iff] at h
        dsimp only at h
        omega
  · rintro ⟨hle, hcase⟩
    refine ⟨hle, ?_⟩
    intro a ha b hb _
    obtain ⟨hxa, hay⟩ := ha
    obtain ⟨hxb, hby⟩ := hb
    rw [le_iff] at hxa hay hxb hby hle
    show a ≤ b ∨ b ≤ a
    rw [le_iff, le_iff]
    omega

/-- From two records later on, the cone is exactly the records reached at one context a record. -/
theorem line_cone_is_the_hops_from_two_records_on (x y : LineRecord)
    (h2 : 2 ≤ y.count - x.count) :
    OnCone x y ↔ x ≤ y ∧ (y.ctx - x.ctx = y.count - x.count ∨
      x.ctx - y.ctx = y.count - x.count) := by
  rw [line_onCone_iff]
  constructor
  · rintro ⟨hle, h | h | h⟩
    · exact ⟨hle, Or.inl h⟩
    · exact ⟨hle, Or.inr h⟩
    · omega
  · rintro ⟨hle, h | h⟩
    · exact ⟨hle, Or.inl h⟩
    · exact ⟨hle, Or.inr (Or.inl h)⟩

theorem waiting_one_record_is_on_the_cone (x : LineRecord) :
    OnCone x ⟨x.count + 1, x.ctx⟩ := by
  rw [line_onCone_iff]
  refine ⟨?_, Or.inr (Or.inr ?_)⟩
  · rw [le_iff]
    dsimp only
    constructor <;> omega
  · dsimp only
    omega

theorem waiting_two_records_is_inside (x : LineRecord) :
    InsideCone x ⟨x.count + 2, x.ctx⟩ := by
  have hle : x ≤ (⟨x.count + 2, x.ctx⟩ : LineRecord) := by
    rw [le_iff]
    dsimp only
    constructor <;> omega
  refine ⟨hle, fun hch => ?_⟩
  have h := ((line_onCone_iff _ _).mp ⟨hle, hch⟩).2
  dsimp only at h
  omega

/-- The line's records do not fill the grid of its two ways. -/
theorem toTwoWay_does_not_hold_all_between : ¬ HoldsAllBetween toTwoWay := by
  intro hall
  have hlo : toTwoWay ⟨0, 0⟩ ≤ ((1, 0) : ℤ × ℤ) := by
    rw [Prod.le_def]
    simp [toTwoWay]
  have hhi : ((1, 0) : ℤ × ℤ) ≤ toTwoWay ⟨1, 0⟩ := by
    rw [Prod.le_def]
    simp [toTwoWay]
  obtain ⟨z, hz⟩ := hall ⟨0, 0⟩ ⟨1, 0⟩ ((1, 0) : ℤ × ℤ) hlo hhi
  have h1 := (Prod.ext_iff.mp hz).1
  have h2 := (Prod.ext_iff.mp hz).2
  simp only [toTwoWay] at h1 h2
  omega

/-- Waiting one record reads as on the cone in the line world, and not in the grid of its two ways. -/
theorem waiting_is_on_the_cone_for_want_of_a_record_between :
    OnCone (⟨0, 0⟩ : LineRecord) ⟨1, 0⟩ ∧
    ¬ OnCone (toTwoWay ⟨0, 0⟩) (toTwoWay ⟨1, 0⟩) := by
  refine ⟨waiting_one_record_is_on_the_cone ⟨0, 0⟩, ?_⟩
  intro h
  have h' := ((APFPaper6.TwoWayWorld.onCone_iff_one_way _ _).mp h).2
  simp [toTwoWay] at h'

theorem interval_eq_cells (x y : LineRecord) :
    interval x y =
      ((toTwoWay y).1 - (toTwoWay x).1) * ((toTwoWay y).2 - (toTwoWay x).2) := by
  simp only [interval, toTwoWay]
  ring

theorem interval_nonneg_of_le (x y : LineRecord) (h : x ≤ y) : 0 ≤ interval x y := by
  obtain ⟨h1, h2⟩ := (le_iff x y).mp h
  rw [interval_eq_cells]
  apply mul_nonneg
  · simp only [toTwoWay]
    omega
  · simp only [toTwoWay]
    omega

theorem interval_zero_iff_on_the_hops (x y : LineRecord) :
    interval x y = 0 ↔ (y.ctx - x.ctx = y.count - x.count ∨
      x.ctx - y.ctx = y.count - x.count) := by
  rw [interval_eq_cells, mul_eq_zero]
  simp only [toTwoWay]
  constructor
  · rintro (h | h)
    · right
      omega
    · left
      omega
  · rintro (h | h)
    · right
      omega
    · left
      omega

/-- The records later add over any record between. -/
theorem records_later_add (x z y : LineRecord) :
    (z.count - x.count) + (y.count - z.count) = y.count - x.count := by
  omega

/-- A clock that reads the interval reads no more on two legs than on the straight stretch. -/
theorem moving_clock_reads_less (x z y : LineRecord) (hxz : x ≤ z) (hzy : z ≤ y) (s t r : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) (hs2 : s ^ 2 = ((interval x z : ℤ) : ℝ))
    (ht2 : t ^ 2 = ((interval z y : ℤ) : ℝ)) (hr2 : r ^ 2 = ((interval x y : ℤ) : ℝ)) :
    s + t ≤ r := by
  obtain ⟨h1, h2⟩ := (le_iff x z).mp hxz
  obtain ⟨h3, h4⟩ := (le_iff z y).mp hzy
  have ia : (0 : ℤ) ≤ (z.count - x.count) + (z.ctx - x.ctx) := by omega
  have ib : (0 : ℤ) ≤ (z.count - x.count) - (z.ctx - x.ctx) := by omega
  have ic : (0 : ℤ) ≤ (y.count - z.count) + (y.ctx - z.ctx) := by omega
  have id' : (0 : ℤ) ≤ (y.count - z.count) - (y.ctx - z.ctx) := by omega
  have ha : (0 : ℝ) ≤ (((z.count - x.count) + (z.ctx - x.ctx) : ℤ) : ℝ) := by exact_mod_cast ia
  have hb : (0 : ℝ) ≤ (((z.count - x.count) - (z.ctx - x.ctx) : ℤ) : ℝ) := by exact_mod_cast ib
  have hc : (0 : ℝ) ≤ (((y.count - z.count) + (y.ctx - z.ctx) : ℤ) : ℝ) := by exact_mod_cast ic
  have hd : (0 : ℝ) ≤ (((y.count - z.count) - (y.ctx - z.ctx) : ℤ) : ℝ) := by exact_mod_cast id'
  refine APFPaper6.TwoWayWorld.sum_le_of_squares_eq_cells _ _ _ _ s t r ha hb hc hd hs ht hr ?_ ?_ ?_
  · rw [hs2]
    simp only [interval]
    push_cast
    ring
  · rw [ht2]
    simp only [interval]
    push_cast
    ring
  · rw [hr2]
    simp only [interval]
    push_cast
    ring

/-- Out three contexts in five records and back in five. -/
theorem out_three_contexts_and_back :
    interval ⟨0, 0⟩ ⟨5, 3⟩ = 16 ∧ interval ⟨5, 3⟩ ⟨10, 0⟩ = 16 ∧ interval ⟨0, 0⟩ ⟨10, 0⟩ = 100 ∧
    (⟨0, 0⟩ : LineRecord) ≤ ⟨5, 3⟩ ∧ (⟨5, 3⟩ : LineRecord) ≤ ⟨10, 0⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [interval]
  · simp [interval]
  · simp [interval]
  · rw [le_iff]
    dsimp only
    constructor <;> omega
  · rw [le_iff]
    dsimp only
    constructor <;> omega

end APFPaper6.LineWorld
