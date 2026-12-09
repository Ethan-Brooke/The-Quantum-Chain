/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_a_number_is_exactly_what_a_count_reads_where_ways_meet_what_follows_and_what_does_not
title: Where two collections of ways hold one number exactly when they count the same with every collection beyond what each counts alone, and what is counted takes collections one and two at a time, the number where two meet is fixed by their two numbers, whatever the order and the grouping; a step that keeps every count and can be undone carries a collection on by its number alone and multiplies every number by one of the four quarter turns; and a step that does not keep the count need not carry by the number alone
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-20 13:52 HST, to this seat's question "Is a way's number exactly what a
 count can read of it where it meets other ways, and nothing more?": "Yes"
 (RULING_a_ways_number_is_exactly_what_a_count_can_read_of_it_where_it_meets_other_ways_and_nothing_more_2026-11-20).
 His ruling of 2026-11-19 09:43 HST to the pull-back seat that what is counted is the ways one at a
 time and two at a time. His yes of 2026-11-20 13:28 HST that a way's carrying goes with the quarter
 turn. Thm_APFPaper6_numbers_add_where_ways_meet_from_what_is_counted_one_and_two_at_a_time (pass 113).
 Thm_APFPaper6_numbers_multiply_along_a_way_from_adding_where_ways_meet_and_the_quarter_turn (pass 112).
consumes_inputs: none.
statement: C is any type of collections of ways; W gives the whole number a collection counts; meet
 joins two; num gives a collection's number, of any type N in the first six theorems.
 THE RULED SENTENCE AS TYPED (hexact): two collections hold one number exactly when they count the same
 with every collection beyond what each counts alone. hpairs is as in pass 113.
 (the_number_where_two_meet_is_fixed_by_their_two_numbers) from hpairs and hexact, the number of two
 collections that meet is fixed by the numbers of the two.
 (the_number_where_two_meet_does_not_depend_on_the_order),
 (the_number_where_three_meet_does_not_depend_on_the_grouping),
 (a_collection_met_with_both_can_be_cancelled) the same, for the order, the grouping, and cancelling.
 (the_two_readings_and_nothing_more_give_the_ruled_sentence) hread1, hread2 and hmore of pass 113 give
 hexact. (with_two_readings_that_fix_the_rest_one_number_iff_the_same_two_readings) from hexact, where
 the readings against two fixed collections fix all the others (htwo), two collections hold one number
 exactly when those two readings agree.
 (a_step_that_keeps_every_count_and_can_be_undone_carries_by_the_number_alone) from hexact, hway (two
 that meet, carried on, are the two carried on and then met), hkeep (the step changes no collection's
 count) and honto (every collection is some collection carried on): collections with one number have
 one number after the step. Uses no hpairs.
 (a_step_that_keeps_every_count_and_can_be_undone_multiplies_every_number_by_one_number) with hpairs,
 hread1, hread2, hmore, hall, and the quarter turn said of collections (hturnnum: turning a collection
 a quarter turns its number; hturncarry: the number of a turned collection carried on is the quarter
 turn of the number of the collection carried on): some one number multiplies every number.
 (such_a_step_multiplies_by_one_of_the_four_quarter_turns) where also the count is the two squares of
 the number, that one number is (1, 0), (-1, 0), (0, 1) or (0, -1).
 (the_conditions_can_be_met_by_any_number_of_weight_one) all the conditions hold together for pairs
 of whole numbers and the product with any pair whose two squares total one.
 CONTROL (a_part_no_count_reads_now_can_be_read_after_a_step_that_does_not_keep_the_count): hpairs,
 hexact, hway and honto all hold, and two collections with one number have two numbers after the step.
reading: his yes of 13:52 HST, with his ruling on what is counted, gives numbers that combine where
 ways meet with no further condition. For a step that keeps every count and can be undone it also gives
 "carried on by the number alone", which pass 112 took as a condition. For any other step it does not.
not_claimed: that any step keeps every count (hkeep) or can be undone (honto): CONDITIONS. One branch
 at a corner of the kept rule multiplies by (1, 1) or (-1, 1); by hand it does neither, so nothing here
 covers it. That honto is needed: not
 shown. That the count is the two squares. hread1, hread2, htwo, hway, hall, hturnnum, hturncarry:
 CONDITIONS, as worded by this seat. That hexact is all his yes meant. A chance. Born.
-/
import Theorems.Thm_APFPaper6_numbers_add_where_ways_meet_from_what_is_counted_one_and_two_at_a_time

set_option autoImplicit false
namespace APFPaper6.TurnRule

universe u v

/-- The number of two collections that meet is fixed by the numbers of the two. -/
theorem the_number_where_two_meet_is_fixed_by_their_two_numbers {C : Type u} {N : Type v}
    (W : C → ℤ) (num : C → N) (meet : C → C → C)
    (hpairs : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (hexact : ∀ c d : C, num c = num d ↔
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e)
    (c c' d d' : C) (hc : num c = num c') (hd : num d = num d') :
    num (meet c d) = num (meet c' d') := by
  rw [hexact]
  intro e
  have h1 := hpairs c d e
  have h2 := hpairs c' d' e
  have h3 := (hexact c c').mp hc e
  have h4 := (hexact d d').mp hd e
  linarith

/-- The number where two meet does not depend on the order. -/
theorem the_number_where_two_meet_does_not_depend_on_the_order {C : Type u} {N : Type v}
    (W : C → ℤ) (num : C → N) (meet : C → C → C)
    (hpairs : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (hexact : ∀ c d : C, num c = num d ↔
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e)
    (c d : C) : num (meet c d) = num (meet d c) := by
  rw [hexact]
  intro e
  have h1 := hpairs c d e
  have h2 := hpairs d c e
  linarith

/-- The number where three meet does not depend on the grouping. -/
theorem the_number_where_three_meet_does_not_depend_on_the_grouping {C : Type u} {N : Type v}
    (W : C → ℤ) (num : C → N) (meet : C → C → C)
    (hpairs : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (hexact : ∀ c d : C, num c = num d ↔
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e)
    (a b c : C) : num (meet (meet a b) c) = num (meet a (meet b c)) := by
  rw [hexact]
  intro e
  have h1 := hpairs (meet a b) c e
  have h2 := hpairs a b e
  have h3 := hpairs a (meet b c) e
  have h4 := hpairs b c e
  linarith

/-- A collection met with both can be cancelled. -/
theorem a_collection_met_with_both_can_be_cancelled {C : Type u} {N : Type v}
    (W : C → ℤ) (num : C → N) (meet : C → C → C)
    (hpairs : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (hexact : ∀ c d : C, num c = num d ↔
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e)
    (a b c : C) (h : num (meet a c) = num (meet b c)) : num a = num b := by
  rw [hexact]
  intro e
  have h1 := hpairs a c e
  have h2 := hpairs b c e
  have h3 := (hexact (meet a c) (meet b c)).mp h e
  linarith

/-- The two readings of pass 113 and "nothing more" give the ruled sentence as typed. -/
theorem the_two_readings_and_nothing_more_give_the_ruled_sentence {C : Type u}
    (W : C → ℤ) (num : C → ℤ × ℤ) (meet : C → C → C) (e1 e2 : C)
    (hread1 : ∀ c : C, W (meet c e1) - W c - W e1 = 2 * (num c).1)
    (hread2 : ∀ c : C, W (meet c e2) - W c - W e2 = 2 * (num c).2)
    (hmore : ∀ c d : C, num c = num d →
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e) :
    ∀ c d : C, num c = num d ↔
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e := by
  intro c d
  constructor
  · exact hmore c d
  · intro h
    apply Prod.ext
    · have h1 := h e1
      have h2 := hread1 c
      have h3 := hread1 d
      linarith
    · have h1 := h e2
      have h2 := hread2 c
      have h3 := hread2 d
      linarith

/-- Where the readings against two fixed collections fix all the others, two collections hold one
number exactly when those two readings agree. -/
theorem with_two_readings_that_fix_the_rest_one_number_iff_the_same_two_readings
    {C : Type u} {N : Type v} (W : C → ℤ) (num : C → N) (meet : C → C → C) (e1 e2 : C)
    (hexact : ∀ c d : C, num c = num d ↔
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e)
    (htwo : ∀ c d : C, W (meet c e1) - W c - W e1 = W (meet d e1) - W d - W e1 →
      W (meet c e2) - W c - W e2 = W (meet d e2) - W d - W e2 →
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e) (c d : C) :
    num c = num d ↔
      (W (meet c e1) - W c - W e1 = W (meet d e1) - W d - W e1 ∧
        W (meet c e2) - W c - W e2 = W (meet d e2) - W d - W e2) := by
  constructor
  · intro h
    exact ⟨(hexact c d).mp h e1, (hexact c d).mp h e2⟩
  · rintro ⟨h1, h2⟩
    exact (hexact c d).mpr (htwo c d h1 h2)

/-- A step that keeps every count and can be undone carries a collection on by its number alone. -/
theorem a_step_that_keeps_every_count_and_can_be_undone_carries_by_the_number_alone
    {C : Type u} {N : Type v} (W : C → ℤ) (num : C → N) (meet : C → C → C) (carry : C → C)
    (hexact : ∀ c d : C, num c = num d ↔
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e)
    (hway : ∀ c d : C, carry (meet c d) = meet (carry c) (carry d))
    (hkeep : ∀ c : C, W (carry c) = W c)
    (honto : ∀ e : C, ∃ e' : C, carry e' = e) :
    ∀ c d : C, num c = num d → num (carry c) = num (carry d) := by
  intro c d h
  rw [hexact]
  intro e
  obtain ⟨e', rfl⟩ := honto e
  have h1 := (hexact c d).mp h e'
  have hc : W (meet (carry c) (carry e')) = W (meet c e') := by rw [← hway, hkeep]
  have hd : W (meet (carry d) (carry e')) = W (meet d e') := by rw [← hway, hkeep]
  rw [hc, hd, hkeep c, hkeep d, hkeep e']
  exact h1

/-- Such a step multiplies every number by one number. -/
theorem a_step_that_keeps_every_count_and_can_be_undone_multiplies_every_number_by_one_number
    {C : Type u} (W : C → ℤ) (num : C → ℤ × ℤ) (meet : C → C → C) (carry turn : C → C)
    (e1 e2 : C)
    (hpairs : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (hread1 : ∀ c : C, W (meet c e1) - W c - W e1 = 2 * (num c).1)
    (hread2 : ∀ c : C, W (meet c e2) - W c - W e2 = 2 * (num c).2)
    (hmore : ∀ c d : C, num c = num d →
      ∀ e : C, W (meet c e) - W c - W e = W (meet d e) - W d - W e)
    (hway : ∀ c d : C, carry (meet c d) = meet (carry c) (carry d))
    (hkeep : ∀ c : C, W (carry c) = W c)
    (honto : ∀ e : C, ∃ e' : C, carry e' = e)
    (hall : ∀ z : ℤ × ℤ, ∃ c : C, num c = z)
    (hturnnum : ∀ c : C, num (turn c) = gmul (0, 1) (num c))
    (hturncarry : ∀ c : C, num (carry (turn c)) = gmul (0, 1) (num (carry c))) :
    ∃ k : ℤ × ℤ, ∀ c : C, num (carry c) = gmul k (num c) := by
  have hexact :=
    the_two_readings_and_nothing_more_give_the_ruled_sentence W num meet e1 e2 hread1 hread2 hmore
  have halone :=
    a_step_that_keeps_every_count_and_can_be_undone_carries_by_the_number_alone W num meet carry
      hexact hway hkeep honto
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

/-- Where the count is the two squares of the number, a step that keeps every count and multiplies
every number by one number multiplies by one of the four quarter turns. -/
theorem such_a_step_multiplies_by_one_of_the_four_quarter_turns {C : Type u}
    (W : C → ℤ) (num : C → ℤ × ℤ) (carry : C → C) (k : ℤ × ℤ)
    (hW : ∀ c : C, W c = (num c).1 ^ 2 + (num c).2 ^ 2)
    (hkeep : ∀ c : C, W (carry c) = W c)
    (hall : ∀ z : ℤ × ℤ, ∃ c : C, num c = z)
    (hmul : ∀ c : C, num (carry c) = gmul k (num c)) :
    k = (1, 0) ∨ k = (-1, 0) ∨ k = (0, 1) ∨ k = (0, -1) := by
  obtain ⟨c, hc⟩ := hall (1, 0)
  have h := hkeep c
  rw [hW, hW, hmul, hc] at h
  obtain ⟨a, b⟩ := k
  dsimp only [gmul] at h
  have h' : a ^ 2 + b ^ 2 = 1 := by linarith
  clear h hmul
  have ha1 : a ≤ 1 := by nlinarith [sq_nonneg b, sq_nonneg (a - 2)]
  have ha2 : -1 ≤ a := by nlinarith [sq_nonneg b, sq_nonneg (a + 2)]
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg (b - 2)]
  have hb2 : -1 ≤ b := by nlinarith [sq_nonneg a, sq_nonneg (b + 2)]
  have ha : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

/-- The conditions can all be met together, with the step the product with any pair whose two
squares total one. -/
theorem the_conditions_can_be_met_by_any_number_of_weight_one (k : ℤ × ℤ)
    (hk : k.1 ^ 2 + k.2 ^ 2 = 1) :
    ∃ (W : ℤ × ℤ → ℤ) (num : ℤ × ℤ → ℤ × ℤ) (meet : ℤ × ℤ → ℤ × ℤ → ℤ × ℤ)
      (carry turn : ℤ × ℤ → ℤ × ℤ) (e1 e2 : ℤ × ℤ),
      (∀ a b c : ℤ × ℤ, W (meet (meet a b) c) =
          W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c) ∧
        (∀ c : ℤ × ℤ, W (meet c e1) - W c - W e1 = 2 * (num c).1) ∧
        (∀ c : ℤ × ℤ, W (meet c e2) - W c - W e2 = 2 * (num c).2) ∧
        (∀ c d : ℤ × ℤ, num c = num d →
          ∀ e : ℤ × ℤ, W (meet c e) - W c - W e = W (meet d e) - W d - W e) ∧
        (∀ c d : ℤ × ℤ, carry (meet c d) = meet (carry c) (carry d)) ∧
        (∀ c : ℤ × ℤ, W (carry c) = W c) ∧
        (∀ e : ℤ × ℤ, ∃ e' : ℤ × ℤ, carry e' = e) ∧
        (∀ z : ℤ × ℤ, ∃ c : ℤ × ℤ, num c = z) ∧
        (∀ c : ℤ × ℤ, num (turn c) = gmul (0, 1) (num c)) ∧
        (∀ c : ℤ × ℤ, num (carry (turn c)) = gmul (0, 1) (num (carry c))) ∧
        (∀ c : ℤ × ℤ, num (carry c) = gmul k (num c)) := by
  refine ⟨fun z => z.1 ^ 2 + z.2 ^ 2, fun z => z, fun c d => (c.1 + d.1, c.2 + d.2), gmul k,
    gmul (0, 1), (1, 0), (0, 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    dsimp only
    ring
  · intro c
    dsimp only
    ring
  · intro c
    dsimp only
    ring
  · intro c d h e
    dsimp only at h
    rw [h]
  · intro c d
    exact (multiplying_by_a_number_adds_and_goes_with_the_quarter_turn k).1 c d
  · intro c
    show (gmul k c).1 ^ 2 + (gmul k c).2 ^ 2 = c.1 ^ 2 + c.2 ^ 2
    unfold gmul
    dsimp only
    have h2 : (k.1 ^ 2 + k.2 ^ 2) * (c.1 ^ 2 + c.2 ^ 2) = c.1 ^ 2 + c.2 ^ 2 := by
      rw [hk, one_mul]
    linarith
  · intro e
    refine ⟨gmul (k.1, -k.2) e, ?_⟩
    unfold gmul
    apply Prod.ext
    · dsimp only
      have h2 : (k.1 ^ 2 + k.2 ^ 2) * e.1 = e.1 := by rw [hk, one_mul]
      linarith
    · dsimp only
      have h2 : (k.1 ^ 2 + k.2 ^ 2) * e.2 = e.2 := by rw [hk, one_mul]
      linarith
  · intro z
    exact ⟨z, rfl⟩
  · intro c
    rfl
  · intro c
    exact (multiplying_by_a_number_adds_and_goes_with_the_quarter_turn k).2 c
  · intro c
    rfl

/-- Control: the ruled sentence as typed, counting one and two at a time, carrying way by way and a
step that can be undone all hold, and two collections with one number have two numbers after the
step. The step does not keep the count. -/
theorem a_part_no_count_reads_now_can_be_read_after_a_step_that_does_not_keep_the_count :
    ∃ (W : ℤ × ℤ × ℤ → ℤ) (num : ℤ × ℤ × ℤ → ℤ × ℤ)
      (meet : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ) (carry : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ),
      (∀ a b c : ℤ × ℤ × ℤ, W (meet (meet a b) c) =
          W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c) ∧
        (∀ c d : ℤ × ℤ × ℤ, num c = num d ↔
          ∀ e : ℤ × ℤ × ℤ, W (meet c e) - W c - W e = W (meet d e) - W d - W e) ∧
        (∀ c d : ℤ × ℤ × ℤ, carry (meet c d) = meet (carry c) (carry d)) ∧
        (∀ e : ℤ × ℤ × ℤ, ∃ e' : ℤ × ℤ × ℤ, carry e' = e) ∧
        ¬ (∀ c d : ℤ × ℤ × ℤ, num c = num d → num (carry c) = num (carry d)) := by
  refine ⟨fun z => z.1 ^ 2 + z.2.1 ^ 2, fun z => (z.1, z.2.1),
    fun a b => (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2),
    fun z => (z.1 + z.2.2, z.2.1, z.2.2), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c
    dsimp only
    ring
  · intro c d
    dsimp only
    constructor
    · intro h e
      rw [Prod.mk.injEq] at h
      rw [h.1, h.2]
    · intro h
      have h1 := h (1, 0, 0)
      have h2 := h (0, 1, 0)
      dsimp only at h1 h2
      rw [Prod.mk.injEq]
      constructor
      · linarith
      · linarith
  · intro c d
    show ((c.1 + d.1) + (c.2.2 + d.2.2), c.2.1 + d.2.1, c.2.2 + d.2.2) =
      ((c.1 + c.2.2) + (d.1 + d.2.2), c.2.1 + d.2.1, c.2.2 + d.2.2)
    rw [Prod.mk.injEq]
    exact ⟨by ring, rfl⟩
  · intro e
    refine ⟨(e.1 - e.2.2, e.2.1, e.2.2), ?_⟩
    apply Prod.ext
    · dsimp only
      ring
    · rfl
  · intro h
    have h1 := h (0, 0, 0) (0, 0, 1) rfl
    have h2 := congrArg Prod.fst h1
    norm_num at h2

end APFPaper6.TurnRule
