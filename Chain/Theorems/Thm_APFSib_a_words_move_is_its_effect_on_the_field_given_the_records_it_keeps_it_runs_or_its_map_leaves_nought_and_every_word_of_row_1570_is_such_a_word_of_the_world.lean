/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_a_words_move_is_its_effect_on_the_field_given_the_records_it_keeps_it_runs_or_its_map_leaves_nought_and_every_word_of_row_1570_is_such_a_word_of_the_world
title: A word's move is its effect on the field given the records it keeps: it runs, or its map leaves nought; and
 every word of row 1570 is such a word of the world
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 15:33 Pacific: "We already have this or most of it from seeker - derive the
 rest a word's move is its effect on the field given the records it keeps." On file: Seeker 146 and row 1032 (Sib,
 side by side on the grid world's field: every fragment acts on the field part by part, the records a fragment
 leaves do not read the field, and what runs does not add), on the grid of one way. Derived here on the grid of two
 ways, along whole words, with the readings, and tied to row 1570's words.
status: PROVED (standard axioms).
statement: in words. The world is the grid of two ways: a state is the records and the joint field; its fragments
 are a reading of a record, a making by a way at a place on a side, and each way's tick.
 1. A fragment acts on the records and on the field apart: what it leaves of the records reads only the records,
    and what it leaves of the field reads only the field.
 2. So a word that runs leaves its record map of the records and its field map of the field.
 3. So the field a word leaves reads no record: two runs of one word from states with one field leave one field,
    whatever their records.
 4. And the records a word leaves read no field.
 5. A word's field map goes with sums and leaves nought on nought.
 6. A making whose side is closed leaves nought.
 7. Given that every reading along it finds its record, a word runs from a state, leaving its record map of the
    records and its field map of the field, or its field map leaves nought there.
 8. Each way's word of row 1569 (a making, then a tick and a making per hop) is a word of the world with no
    reading, and its field map is the map row 1569 gives it.
 9. So every word of either way of row 1570, run from any state of the world, either runs, keeping its records and
    leaving the word's map of the field, or the word's map leaves nought there.
note: What it shows. A word's move is its field map, given the records it keeps. The records a word keeps are fixed
 by the word and the records it starts from. What the word does to the field is fixed by the word and the field it
 starts from. The two meet only in whether the word runs. A reading runs on the records alone. A making runs on the
 field only as nought against not nought, and where it does not run the word's map already leaves nought. So row
 1570's ring is a ring of moves of words of the world with the record book read in, and clause 28 at a pair of
 places stands with records. What the records do say is which word ran: two words with one field map keep
 different records (row 1603). That is about objects (B01, call 7), not about moves. Research row: not an installed
 count change (record 196). No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OnTheGridOfTwoWaysAFragmentsAndAWordsFieldMapAndRecordMapTheirReadingsAndEachWaysWordsAsWordsOfTheWorld
import Theorems.Thm_APFOne_the_grids_own_words_ending_in_their_context_generate_every_move_at_a_pair_of_places_a_round_of_six_hops_returns_a_way_and_four_rounds_give_its_turn_there

set_option autoImplicit false

namespace APFSib.MoveGivenRecords

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFOne.GridK4

/-- 1. A fragment acts on the records and on the field apart. -/
theorem a_fragment_acts_on_records_and_field_apart {g h : TwoWaysGrid.Ctx} (f : TwoWaysGrid.Fr g h)
    (x : TwoWaysGrid.St) : TwoWaysGrid.act f x = (recsOf f x.1, fieldOf f x.2) := by
  cases f <;> rfl

/-- 2. A word that runs leaves its record map of the records and its field map of the field. -/
theorem a_word_that_runs_leaves_its_record_map_and_its_field_map {g h : TwoWaysGrid.Ctx}
    (W : Word TwoWaysGrid.Fr g h) (x y : TwoWaysGrid.St) (hW : Executes TwoWaysGrid.step W x y) :
    y = (wordRecs W x.1, wordField W x.2) := by
  induction W generalizing x with
  | nil _ => simp only [Executes] at hW; subst hW; rfl
  | cons f w ih =>
    obtain ⟨z, ⟨_, hz⟩, hrest⟩ := hW
    subst hz
    rw [ih _ hrest, a_fragment_acts_on_records_and_field_apart]
    rfl

/-- 3. The field a word leaves reads no record. -/
theorem the_field_a_word_leaves_reads_no_record {g h : TwoWaysGrid.Ctx} (W : Word TwoWaysGrid.Fr g h)
    (x x' y y' : TwoWaysGrid.St) (hW : Executes TwoWaysGrid.step W x y) (hW' : Executes TwoWaysGrid.step W x' y')
    (hf : x.2 = x'.2) : y.2 = y'.2 := by
  rw [a_word_that_runs_leaves_its_record_map_and_its_field_map W x y hW,
    a_word_that_runs_leaves_its_record_map_and_its_field_map W x' y' hW', hf]

/-- 4. The records a word leaves read no field. -/
theorem the_records_a_word_leaves_read_no_field {g h : TwoWaysGrid.Ctx} (W : Word TwoWaysGrid.Fr g h)
    (x x' y y' : TwoWaysGrid.St) (hW : Executes TwoWaysGrid.step W x y) (hW' : Executes TwoWaysGrid.step W x' y')
    (hr : x.1 = x'.1) : y.1 = y'.1 := by
  rw [a_word_that_runs_leaves_its_record_map_and_its_field_map W x y hW,
    a_word_that_runs_leaves_its_record_map_and_its_field_map W x' y' hW', hr]

theorem madeFirstF_add (p : V3) (s : Bool) (Ψ Φ : JField) :
    madeFirstF p s (fadd Ψ Φ) = fadd (madeFirstF p s Ψ) (madeFirstF p s Φ) := by
  funext p' q
  simp only [madeFirstF, fadd]
  split_ifs
  · cases s <;> refine Prod.ext ?_ ?_ <;> ext <;> simp [TwoWays.gainFirst, TwoWays.jadd, nadd]
  · refine Prod.ext ?_ ?_ <;> ext <;> simp [zeroJ, TwoWays.jadd, nadd]

theorem madeSecondF_add (q : V3) (t : Bool) (Ψ Φ : JField) :
    madeSecondF q t (fadd Ψ Φ) = fadd (madeSecondF q t Ψ) (madeSecondF q t Φ) := by
  funext p q'
  simp only [madeSecondF, fadd]
  split_ifs
  · cases t <;> refine Prod.ext ?_ ?_ <;> ext <;> simp [TwoWays.gainSecond, MarkWorld.partOn, TwoWays.jadd, nadd]
  · refine Prod.ext ?_ ?_ <;> ext <;> simp [zeroJ, TwoWays.jadd, nadd]

theorem tickFirst_add (k : Fin 3) (Ψ Φ : JField) :
    tickFirst k (fadd Ψ Φ) = fadd (tickFirst k Ψ) (tickFirst k Φ) := by
  funext p q
  rw [tick_first_at]
  simp only [fadd]
  rw [tick_first_at, tick_first_at]
  refine Prod.ext ?_ ?_ <;> ext <;> simp [TwoWays.jadd, nadd, TwoWays.quarter, nscale] <;> ring

theorem exch_add (Ψ Φ : JField) : exch (fadd Ψ Φ) = fadd (exch Ψ) (exch Φ) := by
  funext p q
  simp only [exch, fadd, swap_add]

theorem tickSecond_add (k : Fin 3) (Ψ Φ : JField) :
    tickSecond k (fadd Ψ Φ) = fadd (tickSecond k Ψ) (tickSecond k Φ) := by
  rw [the_second_ways_tick_is_the_first_ways_with_the_ways_exchanged,
    the_second_ways_tick_is_the_first_ways_with_the_ways_exchanged,
    the_second_ways_tick_is_the_first_ways_with_the_ways_exchanged, exch_add, tickFirst_add, exch_add]

theorem a_fragments_field_map_adds {g h : TwoWaysGrid.Ctx} (f : TwoWaysGrid.Fr g h) (Ψ Φ : JField) :
    fieldOf f (fadd Ψ Φ) = fadd (fieldOf f Ψ) (fieldOf f Φ) := by
  cases f with
  | rd w p s => rfl
  | mk w p s => cases w <;> simp only [fieldOf, madeF, madeFirstF_add, madeSecondF_add]
  | tick1 => exact tickFirst_add _ Ψ Φ
  | tick2 => exact tickSecond_add _ Ψ Φ

theorem a_fragments_field_map_leaves_nought_on_nought {g h : TwoWaysGrid.Ctx} (f : TwoWaysGrid.Fr g h) :
    fieldOf f noField = noField := by
  cases f with
  | rd w p s => rfl
  | mk w p s =>
    funext p' q
    cases w <;> cases s <;> simp only [fieldOf, madeF, madeFirstF, madeSecondF, noField] <;>
      split_ifs <;> rfl
  | tick1 =>
    funext p q
    simp only [fieldOf]
    rw [tick_first_at]
    refine Prod.ext ?_ ?_ <;> ext <;> simp [noField, zeroJ, nadd, TwoWays.quarter, nscale]
  | tick2 =>
    funext p q
    simp only [fieldOf]
    rw [the_second_ways_tick_is_the_first_ways_with_the_ways_exchanged]
    simp only [exch]
    rw [tick_first_at]
    refine Prod.ext ?_ ?_ <;> ext <;>
      simp [noField, zeroJ, nadd, TwoWays.quarter, nscale, swapJ, exch]

/-- 5. A word's field map goes with sums. -/
theorem a_words_field_map_adds {g h : TwoWaysGrid.Ctx} (W : Word TwoWaysGrid.Fr g h) (Ψ Φ : JField) :
    wordField W (fadd Ψ Φ) = fadd (wordField W Ψ) (wordField W Φ) := by
  induction W generalizing Ψ Φ with
  | nil _ => rfl
  | cons f w ih => simp only [wordField, a_fragments_field_map_adds, ih]

/-- 5. A word's field map leaves nought on nought. -/
theorem a_words_field_map_leaves_nought_on_nought {g h : TwoWaysGrid.Ctx} (W : Word TwoWaysGrid.Fr g h) :
    wordField W noField = noField := by
  induction W with
  | nil _ => rfl
  | cons f w ih => simp only [wordField, a_fragments_field_map_leaves_nought_on_nought, ih]

/-- 6. A making whose side is closed leaves nought. -/
theorem a_making_whose_side_is_closed_leaves_nought (w : Bool) (p : V3) (s : Bool) (Ψ : JField)
    (h : ¬ openAt w p s Ψ) : madeF w p s Ψ = noField := by
  funext p' q
  cases w
  · simp only [openAt, openSecondAt, not_exists] at h
    simp only [madeF, madeSecondF, noField]
    split_ifs with hq
    · subst hq
      have h1 := h p'
      simp only [TwoWays.secondOpen, not_or] at h1
      obtain ⟨ha, hb⟩ := h1
      cases s <;> simp only [MarkWorld.SideOpen, not_or, not_not] at ha hb <;>
        refine Prod.ext ?_ ?_ <;> ext <;>
        simp [TwoWays.gainSecond, MarkWorld.partOn, zeroJ, ha.1, ha.2, hb.1, hb.2]
    · rfl
  · simp only [openAt, openFirstAt, not_exists] at h
    simp only [madeF, madeFirstF, noField]
    split_ifs with hp
    · subst hp
      have h1 := h q
      cases s <;> simp only [TwoWays.firstOpen, not_not] at h1 <;>
        simp [TwoWays.gainFirst, zeroJ, h1]
    · rfl

theorem a_fragment_whose_reading_passes_runs_or_its_field_map_leaves_nought {g h : TwoWaysGrid.Ctx}
    (f : TwoWaysGrid.Fr g h) (x : TwoWaysGrid.St) (hR : fragReads f x.1) :
    TwoWaysGrid.runs f x ∨ fieldOf f x.2 = noField := by
  cases f with
  | rd w p s => exact Or.inl hR
  | mk w p s =>
    by_cases ho : openAt w p s x.2
    · exact Or.inl ho
    · exact Or.inr (a_making_whose_side_is_closed_leaves_nought w p s x.2 ho)
  | tick1 => exact Or.inl trivial
  | tick2 => exact Or.inl trivial

/-- 7. Given that its readings find their records, a word runs, or its field map leaves nought. -/
theorem given_its_readings_a_word_runs_or_its_field_map_leaves_nought {g h : TwoWaysGrid.Ctx}
    (W : Word TwoWaysGrid.Fr g h) (x : TwoWaysGrid.St) (hR : ReadsPass W x.1) :
    Executes TwoWaysGrid.step W x (wordRecs W x.1, wordField W x.2) ∨
      wordField W x.2 = noField := by
  induction W generalizing x with
  | nil _ => exact Or.inl rfl
  | cons f w ih =>
    obtain ⟨hf, hw⟩ := hR
    rcases a_fragment_whose_reading_passes_runs_or_its_field_map_leaves_nought f x hf with hrun | hnought
    · have hact := a_fragment_acts_on_records_and_field_apart f x
      have hw' : ReadsPass w (TwoWaysGrid.act f x).1 := by rw [hact]; exact hw
      rcases ih (TwoWaysGrid.act f x) hw' with hex | hz
      · left
        refine ⟨TwoWaysGrid.act f x, ⟨hrun, rfl⟩, ?_⟩
        rw [hact]
        rw [hact] at hex
        exact hex
      · right
        rw [hact] at hz
        exact hz
    · right
      show wordField w (fieldOf f x.2) = noField
      rw [hnought, a_words_field_map_leaves_nought_on_nought]

/-- 8. The first way's hops: no reading, and their field map is row 1569's walk. -/
theorem the_first_ways_hops_read_nothing_and_walk (c : TwoWaysGrid.Ctx) (L : List (V3 × Bool)) :
    (∀ r, ReadsPass (hopsFirst c L).2 r) ∧ ∀ Ψ, wordField (hopsFirst c L).2 Ψ = walk1 (c.1 + 1) L Ψ := by
  induction L generalizing c with
  | nil => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | cons ps rest ih =>
    rcases ps with ⟨p, s⟩
    obtain ⟨ih1, ih2⟩ := ih (c.1 + 1, c.2)
    refine ⟨fun r => ⟨trivial, trivial, ih1 _⟩, fun Ψ => ?_⟩
    show wordField (hopsFirst (c.1 + 1, c.2) rest).2 (madeF true p s (tickFirst (c.1 + 1) Ψ)) =
      walk1 (c.1 + 1) ((p, s) :: rest) Ψ
    rw [ih2]
    rfl

/-- 8. The second way's hops: no reading, and their field map is row 1569's walk. -/
theorem the_second_ways_hops_read_nothing_and_walk (c : TwoWaysGrid.Ctx) (L : List (V3 × Bool)) :
    (∀ r, ReadsPass (hopsSecond c L).2 r) ∧ ∀ Ψ, wordField (hopsSecond c L).2 Ψ = walk2 (c.2 + 1) L Ψ := by
  induction L generalizing c with
  | nil => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | cons qt rest ih =>
    rcases qt with ⟨q, t⟩
    obtain ⟨ih1, ih2⟩ := ih (c.1, c.2 + 1)
    refine ⟨fun r => ⟨trivial, trivial, ih1 _⟩, fun Ψ => ?_⟩
    show wordField (hopsSecond (c.1, c.2 + 1) rest).2 (madeF false q t (tickSecond (c.2 + 1) Ψ)) =
      walk2 (c.2 + 1) ((q, t) :: rest) Ψ
    rw [ih2]
    rfl

/-- 9. Every word of either way of row 1570 is a word of the world whose move, given its records, is its map. -/
theorem every_word_of_row_1570_is_a_word_of_the_world_that_runs_or_whose_map_leaves_nought
    (F : JField → JField) (hF : Words1 F ∨ Words2 F) :
    ∃ (c : TwoWaysGrid.Ctx) (W : WordFrom TwoWaysGrid.Fr c), F = wordField W.2 ∧
      ∀ x : TwoWaysGrid.St, Executes TwoWaysGrid.step W.2 x (wordRecs W.2 x.1, F x.2) ∨
        F x.2 = noField := by
  have key : ∀ (c : TwoWaysGrid.Ctx) (W : WordFrom TwoWaysGrid.Fr c), F = wordField W.2 →
      (∀ r, ReadsPass W.2 r) →
      ∃ (c : TwoWaysGrid.Ctx) (W : WordFrom TwoWaysGrid.Fr c), F = wordField W.2 ∧
        ∀ x : TwoWaysGrid.St, Executes TwoWaysGrid.step W.2 x (wordRecs W.2 x.1, F x.2) ∨
          F x.2 = noField := by
    intro c W hFW hR
    refine ⟨c, W, hFW, fun x => ?_⟩
    rw [hFW]
    exact given_its_readings_a_word_runs_or_its_field_map_leaves_nought W.2 x (hR x.1)
  rcases hF with ⟨p, s, a, L, _, rfl⟩ | ⟨q, t, a, L, _, rfl⟩
  · obtain ⟨h1, h2⟩ := the_first_ways_hops_read_nothing_and_walk (a - 1, 0) L
    refine key (a - 1, 0) (wordFirst (a - 1, 0) p s L) ?_ (fun r => ⟨trivial, h1 _⟩)
    funext Ψ
    show walk1 a L (madeFirstF p s Ψ) = wordField (hopsFirst (a - 1, 0) L).2 (madeF true p s Ψ)
    rw [h2]
    show walk1 a L (madeFirstF p s Ψ) = walk1 (a - 1 + 1) L (madeFirstF p s Ψ)
    have ha : a - 1 + 1 = a := by fin_cases a <;> rfl
    rw [ha]
  · obtain ⟨h1, h2⟩ := the_second_ways_hops_read_nothing_and_walk (0, a - 1) L
    refine key (0, a - 1) (wordSecond (0, a - 1) q t L) ?_ (fun r => ⟨trivial, h1 _⟩)
    funext Ψ
    show walk2 a L (madeSecondF q t Ψ) = wordField (hopsSecond (0, a - 1) L).2 (madeF false q t Ψ)
    rw [h2]
    show walk2 a L (madeSecondF q t Ψ) = walk2 (a - 1 + 1) L (madeSecondF q t Ψ)
    have ha : a - 1 + 1 = a := by fin_cases a <;> rfl
    rw [ha]

end APFSib.MoveGivenRecords
