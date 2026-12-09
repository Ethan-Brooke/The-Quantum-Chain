/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_a_number_is_what_counts_now_and_later_can_read_and_every_step_carries_by_the_number_alone
title: Where two collections of ways hold one number exactly when, after every stretch of carrying on, they count the same with every collection beyond what each counts alone, every step carries a collection on by its number alone; with what is counted taken one and two at a time, the two parts read now, carrying way by way, every number held and the quarter turn, every step multiplies every number by one number, a step that neither keeps the count nor can be undone among them; and the two parts read now then fix every later count
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 14:04 HST, to this seat's question "When you say a count can read it, do
 you include counts made later, after the ways have been carried on further?": "Yes"
 (RULING_what_a_count_can_read_of_a_ways_number_includes_counts_made_later_after_the_ways_are_carried_on_2026-11-20).
 His yes of 13:52 HST that a way's number is exactly what a count can read of it where it meets other
 ways, and nothing more. His ruling of 2026-11-19 09:43 HST on what is counted. His yes of 2026-11-20
 13:28 HST on the quarter turn. Passes 112, 113 and 114 of this seat.
consumes_inputs: none.
statement: C is any type of collections of ways; W gives the whole number a collection counts; meet
 joins two; T is any type of stretches of carrying on and go t carries a collection on by the stretch t.
 THE RULED SENTENCE AS TYPED (hexactL): two collections hold one number exactly when, after every
 stretch, they count the same with every collection beyond what each counts alone.
 (every_step_carries_by_the_number_alone) from hexactL and hafter (a stretch after the step is a
 stretch): collections with one number have one number after the step. Uses nothing else.
 (one_number_gives_the_same_counts_now) from hexactL and a stretch that does nothing: one number gives
 the same counts now, the hmore of pass 113.
 (the_number_where_two_meet_is_fixed_by_their_two_numbers_now_and_later), (..._order_now_and_later),
 (..._grouping_now_and_later), (..._cancelled_now_and_later): the four theorems of pass 114 on meeting,
 on the wider sentence. They now also use hwayL: every stretch carries two that meet to the two
 carried on and then met.
 (the_two_parts_read_now_fix_every_later_count) from hexactL, hread1 and hread2 of pass 113: two
 collections that count the same now with the two fixed collections count the same with every
 collection after every stretch.
 (every_step_multiplies_every_number_by_one_number) from hpairs, hread1, hread2, hexactL, hafter,
 hway, hall and the quarter turn said of collections: some one number multiplies every number. No
 condition that the step keeps the count or can be undone.
 (such_a_step_multiplies_every_count_by_the_two_squares_of_its_number) where also the count is the two
 squares of the number.
 (the_conditions_can_be_met_by_the_product_with_any_number) all the conditions hold together for pairs
 of whole numbers, stretches the products with pairs, and the step the product with any one pair.
 (the_product_with_one_one_neither_keeps_the_count_nor_can_be_undone) the pair (1, 1), a corner number
 of the kept rule: its product changes a count, and (1, 0) is no such product.
 CONTROL (on_the_wider_sentence_a_number_can_hold_what_no_count_reads_now): hpairs, hexactL, hwayL and
 a stretch that does nothing all hold, and two collections that count the same now with every
 collection hold two numbers. So the half of pass 114's sentence that ran from counts now to the
 number is not given by the wider sentence.
reading: his yes of 14:04 HST gives "carried on by the number alone" for every step, the corners
 included, which pass 112 took as a condition. It follows in a few lines; the weight is in his ruling.
not_claimed: that carrying a collection on is carrying its ways on (hway, hwayL): CONDITIONS. That a
 stretch after a step is a stretch (hafter): this seat's typing of "carried on further". hread1, hread2,
 hall, hturnnum, hturncarry: CONDITIONS as worded by this seat. Which number a step multiplies by.
 That any two collections meet: meet is typed as total here, and in the grid world only ways at one
 place with one heading meet; nothing here is typed on the grid world's own data. That he holds the
 consequence the_two_parts_read_now_fix_every_later_count: he was not asked. A chance. Born.
-/
import Theorems.Thm_APFPaper6_a_number_is_exactly_what_a_count_reads_where_ways_meet_what_follows_and_what_does_not

set_option autoImplicit false
namespace APFPaper6.TurnRule

universe u v w

/-- Every step carries a collection on by its number alone. -/
theorem every_step_carries_by_the_number_alone {C : Type u} {N : Type v} {T : Type w}
    (W : C → ℤ) (num : C → N) (meet : C → C → C) (go : T → C → C) (carry : C → C)
    (hexactL : ∀ c d : C, num c = num d ↔
      ∀ (t : T) (e : C), W (meet (go t c) e) - W (go t c) - W e =
        W (meet (go t d) e) - W (go t d) - W e)
    (hafter : ∀ t : T, ∃ t' : T, ∀ c : C, go t' c = go t (carry c)) :
    ∀ c d : C, num c = num d → num (carry c) = num (carry d) := by
  intro c d h
  rw [hexactL]
  intro t e
  obtain ⟨t', ht'⟩ := hafter t
  have h1 := (hexactL c d).mp h t' e
  rw [ht' c, ht' d] at h1
  exact h1

/-- One number gives the same counts now. -/
theorem one_number_gives_the_same_counts_now {C : Type u} {N : Type v} {T : Type w}
    (W : C → ℤ) (num : C → N) (meet : C → C → C) (go : T → C → C) (t0 : T)
    (hexactL : ∀ c d : C, num c = num d ↔
      ∀ (t : T) (e : C), W (meet (go t c) e) - W (go t c) - W e =
        W (meet (go t d) e) - W (go t d) - W e)
    (ht0 : ∀ c : C, go t0 c = c) :
    ∀ c d : C, num c = num d →
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e := by
  intro c d h e
  have h1 := (hexactL c d).mp h t0 e
  rw [ht0 c, ht0 d] at h1
  exact h1

/-- The number where two meet is fixed by their two numbers, on the wider sentence. -/
theorem the_number_where_two_meet_is_fixed_by_their_two_numbers_now_and_later
    {C : Type u} {N : Type v} {T : Type w}
    (W : C → ℤ) (num : C → N) (meet : C → C → C) (go : T → C → C)
    (hpairs : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (hexactL : ∀ c d : C, num c = num d ↔
      ∀ (t : T) (e : C), W (meet (go t c) e) - W (go t c) - W e =
        W (meet (go t d) e) - W (go t d) - W e)
    (hwayL : ∀ (t : T) (c d : C), go t (meet c d) = meet (go t c) (go t d))
    (c c' d d' : C) (hc : num c = num c') (hd : num d = num d') :
    num (meet c d) = num (meet c' d') := by
  rw [hexactL]
  intro t e
  rw [hwayL, hwayL]
  have h1 := hpairs (go t c) (go t d) e
  have h2 := hpairs (go t c') (go t d') e
  have h3 := (hexactL c c').mp hc t e
  have h4 := (hexactL d d').mp hd t e
  linarith

/-- The order does not matter, on the wider sentence. -/
theorem the_number_where_two_meet_does_not_depend_on_the_order_now_and_later
    {C : Type u} {N : Type v} {T : Type w}
    (W : C → ℤ) (num : C → N) (meet : C → C → C) (go : T → C → C)
    (hpairs : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (hexactL : ∀ c d : C, num c = num d ↔
      ∀ (t : T) (e : C), W (meet (go t c) e) - W (go t c) - W e =
        W (meet (go t d) e) - W (go t d) - W e)
    (hwayL : ∀ (t : T) (c d : C), go t (meet c d) = meet (go t c) (go t d))
    (c d : C) : num (meet c d) = num (meet d c) := by
  rw [hexactL]
  intro t e
  rw [hwayL, hwayL]
  have h1 := hpairs (go t c) (go t d) e
  have h2 := hpairs (go t d) (go t c) e
  linarith

/-- The grouping does not matter, on the wider sentence. -/
theorem the_number_where_three_meet_does_not_depend_on_the_grouping_now_and_later
    {C : Type u} {N : Type v} {T : Type w}
    (W : C → ℤ) (num : C → N) (meet : C → C → C) (go : T → C → C)
    (hpairs : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (hexactL : ∀ c d : C, num c = num d ↔
      ∀ (t : T) (e : C), W (meet (go t c) e) - W (go t c) - W e =
        W (meet (go t d) e) - W (go t d) - W e)
    (hwayL : ∀ (t : T) (c d : C), go t (meet c d) = meet (go t c) (go t d))
    (a b c : C) : num (meet (meet a b) c) = num (meet a (meet b c)) := by
  rw [hexactL]
  intro t e
  simp only [hwayL]
  have h1 := hpairs (meet (go t a) (go t b)) (go t c) e
  have h2 := hpairs (go t a) (go t b) e
  have h3 := hpairs (go t a) (meet (go t b) (go t c)) e
  have h4 := hpairs (go t b) (go t c) e
  linarith

/-- A collection met with both can be cancelled, on the wider sentence. -/
theorem a_collection_met_with_both_can_be_cancelled_now_and_later
    {C : Type u} {N : Type v} {T : Type w}
    (W : C → ℤ) (num : C → N) (meet : C → C → C) (go : T → C → C)
    (hpairs : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (hexactL : ∀ c d : C, num c = num d ↔
      ∀ (t : T) (e : C), W (meet (go t c) e) - W (go t c) - W e =
        W (meet (go t d) e) - W (go t d) - W e)
    (hwayL : ∀ (t : T) (c d : C), go t (meet c d) = meet (go t c) (go t d))
    (a b c : C) (h : num (meet a c) = num (meet b c)) : num a = num b := by
  rw [hexactL]
  intro t e
  have h1 := hpairs (go t a) (go t c) e
  have h2 := hpairs (go t b) (go t c) e
  have h3 := (hexactL (meet a c) (meet b c)).mp h t e
  rw [hwayL, hwayL] at h3
  linarith

/-- With the two parts of a number read now, what is read now fixes every later count. -/
theorem the_two_parts_read_now_fix_every_later_count {C : Type u} {T : Type w}
    (W : C → ℤ) (num : C → ℤ × ℤ) (meet : C → C → C) (go : T → C → C) (e1 e2 : C)
    (hread1 : ∀ c : C, W (meet c e1) - W c - W e1 = 2 * (num c).1)
    (hread2 : ∀ c : C, W (meet c e2) - W c - W e2 = 2 * (num c).2)
    (hexactL : ∀ c d : C, num c = num d ↔
      ∀ (t : T) (e : C), W (meet (go t c) e) - W (go t c) - W e =
        W (meet (go t d) e) - W (go t d) - W e)
    (c d : C)
    (h1 : W (meet c e1) - W c - W e1 = W (meet d e1) - W d - W e1)
    (h2 : W (meet c e2) - W c - W e2 = W (meet d e2) - W d - W e2) :
    ∀ (t : T) (e : C), W (meet (go t c) e) - W (go t c) - W e =
      W (meet (go t d) e) - W (go t d) - W e := by
  apply (hexactL c d).mp
  apply Prod.ext
  · have h3 := hread1 c
    have h4 := hread1 d
    linarith
  · have h3 := hread2 c
    have h4 := hread2 d
    linarith

/-- Every step multiplies every number by one number. -/
theorem every_step_multiplies_every_number_by_one_number {C : Type u} {T : Type w}
    (W : C → ℤ) (num : C → ℤ × ℤ) (meet : C → C → C) (go : T → C → C) (carry turn : C → C)
    (e1 e2 : C)
    (hpairs : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (hread1 : ∀ c : C, W (meet c e1) - W c - W e1 = 2 * (num c).1)
    (hread2 : ∀ c : C, W (meet c e2) - W c - W e2 = 2 * (num c).2)
    (hexactL : ∀ c d : C, num c = num d ↔
      ∀ (t : T) (e : C), W (meet (go t c) e) - W (go t c) - W e =
        W (meet (go t d) e) - W (go t d) - W e)
    (hafter : ∀ t : T, ∃ t' : T, ∀ c : C, go t' c = go t (carry c))
    (hway : ∀ c d : C, carry (meet c d) = meet (carry c) (carry d))
    (hall : ∀ z : ℤ × ℤ, ∃ c : C, num c = z)
    (hturnnum : ∀ c : C, num (turn c) = gmul (0, 1) (num c))
    (hturncarry : ∀ c : C, num (carry (turn c)) = gmul (0, 1) (num (carry c))) :
    ∃ k : ℤ × ℤ, ∀ c : C, num (carry c) = gmul k (num c) := by
  have halone := every_step_carries_by_the_number_alone W num meet go carry hexactL hafter
  obtain ⟨f, hf⟩ : ∃ f : ℤ × ℤ → ℤ × ℤ, ∀ c : C, num (carry c) = f (num c) :=
    ⟨fun z => num (carry (Classical.choose (hall z))),
      fun c => halone c _ (Classical.choose_spec (hall (num c))).symm⟩
  have hturn : ∀ x : ℤ × ℤ, f (gmul (0, 1) x) = gmul (0, 1) (f x) := by
    intro x
    obtain ⟨c, hc⟩ := hall x
    rw [← hc, ← hturnnum c, ← hf (turn c), hturncarry c, hf c]
  exact ⟨f (1, 0), one_record_multiplies_every_number_by_one_number num meet carry f
    (numbers_add_where_ways_meet_from_what_is_counted W num meet e1 e2 hpairs hread1 hread2)
    hway hf hall hturn⟩

/-- Where the count is the two squares of the number, a step that multiplies every number by k
multiplies every count by the two squares of k. -/
theorem such_a_step_multiplies_every_count_by_the_two_squares_of_its_number {C : Type u}
    (W : C → ℤ) (num : C → ℤ × ℤ) (carry : C → C) (k : ℤ × ℤ)
    (hW : ∀ c : C, W c = (num c).1 ^ 2 + (num c).2 ^ 2)
    (hmul : ∀ c : C, num (carry c) = gmul k (num c)) :
    ∀ c : C, W (carry c) = (k.1 ^ 2 + k.2 ^ 2) * W c := by
  intro c
  rw [hW, hW, hmul]
  unfold gmul
  dsimp only
  ring

/-- The conditions can all be met together, with the stretches the products with pairs of whole
numbers and the step the product with any one pair. -/
theorem the_conditions_can_be_met_by_the_product_with_any_number (k : ℤ × ℤ) :
    ∃ (W : ℤ × ℤ → ℤ) (num : ℤ × ℤ → ℤ × ℤ) (meet : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ)
      (go : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ) (carry turn : ℤ × ℤ → ℤ × ℤ) (e1 e2 : ℤ × ℤ),
      (∀ a b c : ℤ × ℤ, W (meet (meet a b) c) =
          W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c) ∧
        (∀ c : ℤ × ℤ, W (meet c e1) - W c - W e1 = 2 * (num c).1) ∧
        (∀ c : ℤ × ℤ, W (meet c e2) - W c - W e2 = 2 * (num c).2) ∧
        (∀ c d : ℤ × ℤ, num c = num d ↔
          ∀ (t : ℤ × ℤ) (e : ℤ × ℤ), W (meet (go t c) e) - W (go t c) - W e =
            W (meet (go t d) e) - W (go t d) - W e) ∧
        (∀ t : ℤ × ℤ, ∃ t' : ℤ × ℤ, ∀ c : ℤ × ℤ, go t' c = go t (carry c)) ∧
        (∀ c d : ℤ × ℤ, carry (meet c d) = meet (carry c) (carry d)) ∧
        (∀ z : ℤ × ℤ, ∃ c : ℤ × ℤ, num c = z) ∧
        (∀ c : ℤ × ℤ, num (turn c) = gmul (0, 1) (num c)) ∧
        (∀ c : ℤ × ℤ, num (carry (turn c)) = gmul (0, 1) (num (carry c))) ∧
        (∀ c : ℤ × ℤ, num (carry c) = gmul k (num c)) := by
  refine ⟨fun z => z.1 ^ 2 + z.2 ^ 2, fun z => z, fun c d => (c.1 + d.1, c.2 + d.2),
    fun t c => gmul t c, gmul k, gmul (0, 1), (1, 0), (0, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro a b c
    dsimp only
    ring
  · intro c
    dsimp only
    ring
  · intro c
    dsimp only
    ring
  · intro c d
    dsimp only
    constructor
    · rintro rfl t e
      rfl
    · intro h
      have h1 := h (1, 0) (1, 0)
      have h2 := h (1, 0) (0, 1)
      dsimp only [gmul] at h1 h2
      apply Prod.ext
      · linarith
      · linarith
  · intro t
    refine ⟨gmul t k, fun c => ?_⟩
    show gmul (gmul t k) c = gmul t (gmul k c)
    unfold gmul
    apply Prod.ext <;> dsimp only <;> ring
  · intro c d
    exact (multiplying_by_a_number_adds_and_goes_with_the_quarter_turn k).1 c d
  · intro z
    exact ⟨z, rfl⟩
  · intro c
    rfl
  · intro c
    exact (multiplying_by_a_number_adds_and_goes_with_the_quarter_turn k).2 c
  · intro c
    rfl

/-- The product with (1, 1), a corner number of the kept rule, changes a count, and (1, 0) is no
such product. So that step neither keeps every count nor can be undone. -/
theorem the_product_with_one_one_neither_keeps_the_count_nor_can_be_undone :
    (∃ c : ℤ × ℤ, (gmul (1, 1) c).1 ^ 2 + (gmul (1, 1) c).2 ^ 2 ≠ c.1 ^ 2 + c.2 ^ 2) ∧
      ¬ ∃ e' : ℤ × ℤ, gmul (1, 1) e' = (1, 0) := by
  constructor
  · refine ⟨(1, 0), ?_⟩
    unfold gmul
    norm_num
  · rintro ⟨⟨a, b⟩, h⟩
    unfold gmul at h
    dsimp only at h
    rw [Prod.mk.injEq] at h
    omega

/-- Control: on the wider sentence a number can hold what no count reads now. -/
theorem on_the_wider_sentence_a_number_can_hold_what_no_count_reads_now :
    ∃ (W : ℤ × ℤ × ℤ → ℤ) (num : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
      (meet : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ) (go : ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ),
      (∀ a b c : ℤ × ℤ × ℤ, W (meet (meet a b) c) =
          W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c) ∧
        (∀ c d : ℤ × ℤ × ℤ, num c = num d ↔
          ∀ (t : ℤ) (e : ℤ × ℤ × ℤ), W (meet (go t c) e) - W (go t c) - W e =
            W (meet (go t d) e) - W (go t d) - W e) ∧
        (∀ (t : ℤ) (c d : ℤ × ℤ × ℤ), go t (meet c d) = meet (go t c) (go t d)) ∧
        (∀ c : ℤ × ℤ × ℤ, go 0 c = c) ∧
        ∃ c d : ℤ × ℤ × ℤ,
          (∀ e : ℤ × ℤ × ℤ, W (meet c e) - W c - W e = W (meet d e) - W d - W e) ∧
            num c ≠ num d := by
  refine ⟨fun z => z.1 ^ 2 + z.2.1 ^ 2, fun z => z,
    fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2),
    fun t z => (z.1 + t * z.2.2, z.2.1, z.2.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    dsimp only
    ring
  · intro c d
    dsimp only
    constructor
    · rintro rfl t e
      rfl
    · intro h
      have h1 := h 0 (1, 0, 0)
      have h2 := h 0 (0, 1, 0)
      have h3 := h 1 (1, 0, 0)
      dsimp only at h1 h2 h3
      have k1 : c.1 = d.1 := by linarith
      have k2 : c.2.1 = d.2.1 := by linarith
      have k3 : c.2.2 = d.2.2 := by linarith
      exact Prod.ext k1 (Prod.ext k2 k3)
  · intro t c d
    show ((c.1 + d.1) + t * (c.2.2 + d.2.2), c.2.1 + d.2.1, c.2.2 + d.2.2) =
      ((c.1 + t * c.2.2) + (d.1 + t * d.2.2), c.2.1 + d.2.1, c.2.2 + d.2.2)
    rw [Prod.mk.injEq]
    exact ⟨by ring, rfl⟩
  · intro c
    apply Prod.ext
    · dsimp only
      ring
    · rfl
  · refine ⟨(0, 0, 0), (0, 0, 1), ?_, ?_⟩
    · intro e
      rfl
    · intro h
      have h1 := congrArg (fun z : ℤ × ℤ × ℤ => z.2.2) h
      norm_num at h1

end APFPaper6.TurnRule
