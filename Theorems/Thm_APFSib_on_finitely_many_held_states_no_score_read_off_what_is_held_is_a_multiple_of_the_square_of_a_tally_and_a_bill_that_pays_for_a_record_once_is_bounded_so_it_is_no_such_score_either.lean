/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-04; not gated, not reviewed)
name: APFSib_on_finitely_many_held_states_no_score_read_off_what_is_held_is_a_multiple_of_the_square_of_a_tally_and_a_bill_that_pays_for_a_record_once_is_bounded_so_it_is_no_such_score_either
title: Piece 1a tried against finiteness. On finitely many held states no score read off what is held is a
 fixed multiple of the square of a tally, unless it is nought; a bounded score that is fourfold when the tally
 is doubled is nought; and a bill that pays for each record once, on finitely many records, is bounded, so it is
 no such score
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-04 12:43 Pacific: "1a", to this seat's next step "state piece 1a in one
 sentence and try to break it with a world of the six". A direction, NOT a ruling. Piece 1a as this seat's L1
 table version 5 words it: "A place, or a joint, holds a tally of unit ways: each way as often as it comes."
 The author's ruling of 2026-11-18 15:17 HST, by the pull-back seat's record: finitely many held states in
 each context, with a continuum only as the limit over finer contexts. The words of input B06 at revision
 2026-11-28.1, read today from the installed file: "each distinction has one record, the same in every
 protocol" and "Every process pays epsilon for each record it keeps, and nothing else". Of a kind with the
 builder's pass 351 (a step that loses nothing on finitely many states comes back), which is not used here.
 The ruled sentence of 2026-11-19 09:43 HST as the builder typed it on 2026-11-20 in
 Thm_APFPaper6_numbers_add_where_ways_meet_from_what_is_counted_one_and_two_at_a_time (three collections
 together count what the three pairs count, less what the three count alone); it is restated here as a
 hypothesis and his file is not imported.
status: PROVED on their hypotheses. Scores and bills are whole numbers, a bill being counted in units of
 epsilon. No form of an input is declared, assumed or consumed, and no world of the six is built here: "a
 context has finitely many held states" enters only as the hypothesis that the type of held states is finite,
 and "pays for each record once" only as: the bill is the number of distinct records kept. NOT typed: that a
 tally to the fineness of a context is what a place holds; anything of a family of finer contexts.
statement: in words. (1) If a place has finitely many held states, some two tallies of different size are held
 alike. (2) So no score read off what is held is a fixed whole multiple of the tally times itself at every
 tally, unless the multiple is nought. (3) A score on tallies that is bounded, and fourfold whenever the tally
 is doubled, is nought at every tally. (4) Keeping a record that is already kept adds nothing to a bill that
 pays for each record once; and a side made any number of times over keeps one record. (5) On finitely many
 records such a bill is at most the number of records. (6) So if it were fourfold whenever the tally is doubled
 it would be nought at every tally. (7) Control. A count that comes round in four can be held on four states:
 it tells the first four tallies apart, and a tally and the tally with four more are held alike.
 (8) Under the ruled sentence of 19 November, a collection that joined with itself is itself counts nothing.
 (9) Under the same sentence, where there are finitely many collections, a way joined to itself over and over
 counts nothing at any number of times.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace APFSib.TallyInOneContext

/-- 1. On finitely many held states, some two tallies of different size are held alike. -/
theorem on_finitely_many_held_states_some_two_tallies_of_different_size_are_held_alike
    {S : Type*} [Finite S] (held : ℕ → S) :
    ∃ n m : ℕ, n ≠ m ∧ held n = held m := by
  by_contra hcon
  apply not_injective_infinite_finite held
  intro a b hab
  by_contra hne
  exact hcon ⟨a, b, hne, hab⟩

/-- 2. On finitely many held states, no score read off what is held is a fixed multiple of the tally times
itself at every tally, unless the multiple is nought. -/
theorem on_finitely_many_held_states_no_score_read_off_what_is_held_is_a_multiple_of_the_tally_times_itself_unless_nought
    {S : Type*} [Finite S] (held : ℕ → S) (score : S → ℤ) (c : ℤ)
    (hq : ∀ n : ℕ, score (held n) = c * ((n : ℤ) * (n : ℤ))) :
    c = 0 := by
  obtain ⟨n, m, hne, heq⟩ :=
    on_finitely_many_held_states_some_two_tallies_of_different_size_are_held_alike held
  by_contra hc
  have h1 : c * ((n : ℤ) * (n : ℤ)) = c * ((m : ℤ) * (m : ℤ)) := by
    rw [← hq n, ← hq m, heq]
  have h2 : (n : ℤ) * (n : ℤ) = (m : ℤ) * (m : ℤ) := mul_left_cancel₀ hc h1
  have h3 : n * n = m * m := by exact_mod_cast h2
  exact hne (Nat.mul_self_inj.mp h3)

/-- 3. A bounded score that is fourfold whenever the tally is doubled is nought at every tally. -/
theorem a_bounded_score_that_is_fourfold_when_the_tally_is_doubled_is_nought
    (score : ℕ → ℤ) (bound : ℤ) (hB : ∀ n : ℕ, |score n| ≤ bound)
    (h4 : ∀ n : ℕ, score (2 * n) = 4 * score n) :
    ∀ n : ℕ, score n = 0 := by
  intro n
  by_contra hne
  have hpos : 1 ≤ |score n| := Int.one_le_abs hne
  have key : ∀ k : ℕ, |score (2 ^ k * n)| = 4 ^ k * |score n| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
      rw [e, h4, abs_mul, ih]
      have h4abs : |(4 : ℤ)| = 4 := by norm_num
      rw [h4abs]
      ring
  have big : ∀ k : ℕ, (k : ℤ) < 4 ^ k := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hp : (0 : ℤ) < 4 ^ k := by positivity
      rw [pow_succ]
      push_cast
      nlinarith
  have hb0 : 0 ≤ bound := le_trans (abs_nonneg _) (hB n)
  have hk := big bound.toNat
  have hcast : (bound.toNat : ℤ) = bound := Int.toNat_of_nonneg hb0
  have h1 := hB (2 ^ bound.toNat * n)
  rw [key] at h1
  have hp : (0 : ℤ) < 4 ^ bound.toNat := by positivity
  nlinarith

/-- 4a. Keeping a record that is already kept adds nothing to a bill that pays for each record once. -/
theorem keeping_a_record_already_kept_adds_nothing_to_a_bill_that_pays_for_each_record_once
    {R : Type*} [DecidableEq R] (kept : Finset R) (r : R) (hr : r ∈ kept) :
    (insert r kept).card = kept.card := by
  rw [Finset.insert_eq_of_mem hr]

/-- 4b. A side made any number of times over keeps one record. -/
theorem a_side_made_any_number_of_times_over_keeps_one_record
    {R : Type*} [DecidableEq R] (r : R) (n : ℕ) :
    (List.replicate (n + 1) r).toFinset.card = 1 := by
  rw [List.toFinset_replicate_of_ne_zero (Nat.succ_ne_zero n), Finset.card_singleton]

/-- 5. On finitely many records, a bill that pays for each record once is at most the number of records. -/
theorem on_finitely_many_records_a_bill_that_pays_for_each_record_once_is_at_most_their_number
    {R : Type*} [Fintype R] (kept : Finset R) :
    kept.card ≤ Fintype.card R :=
  Finset.card_le_univ kept

/-- 6. So such a bill, if it were fourfold whenever the tally is doubled, would be nought at every tally. -/
theorem a_bill_that_pays_for_each_record_once_on_finitely_many_records_is_no_score_that_is_fourfold_when_the_tally_is_doubled
    {R : Type*} [Fintype R] (kept : ℕ → Finset R)
    (h4 : ∀ n : ℕ, (kept (2 * n)).card = 4 * (kept n).card) :
    ∀ n : ℕ, (kept n).card = 0 := by
  intro n
  have h := a_bounded_score_that_is_fourfold_when_the_tally_is_doubled_is_nought
    (fun k => ((kept k).card : ℤ)) (Fintype.card R)
    (by
      intro k
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast Finset.card_le_univ (kept k))
    (by
      intro k
      show ((kept (2 * k)).card : ℤ) = 4 * ((kept k).card : ℤ)
      exact_mod_cast h4 k)
    n
  exact_mod_cast h

/-- 7. Control. A count that comes round in four can be held on four states. -/
theorem control_a_count_that_comes_round_in_four_is_held_on_four_states :
    (∀ a b : ℕ, a < 4 → b < 4 → a % 4 = b % 4 → a = b)
      ∧ ∀ n : ℕ, (n + 4) % 4 = n % 4 := by
  refine ⟨?_, ?_⟩
  · intro a b ha hb h
    omega
  · intro n
    omega

/-- 8. Under the ruled sentence of 19 November, a collection that joined with itself is itself counts
nothing. So whatever counts for something is held twice when it comes twice. -/
theorem under_the_ruled_sentence_a_collection_that_joined_with_itself_is_itself_counts_nothing
    {C : Type*} (W : C → ℤ) (meet : C → C → C)
    (h : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (x : C) (hx : meet x x = x) :
    W x = 0 := by
  have h1 := h x x x
  rw [hx, hx] at h1
  linarith

/-- 9. Under the ruled sentence, where there are finitely many collections, a way joined to itself over and
over counts nothing at any number of times. -/
theorem under_the_ruled_sentence_on_finitely_many_collections_a_way_joined_to_itself_over_and_over_counts_nothing
    {C : Type*} [Finite C] (W : C → ℤ) (meet : C → C → C)
    (h : ∀ a b c : C, W (meet (meet a b) c) =
        W (meet a b) + W (meet a c) + W (meet b c) - W a - W b - W c)
    (x : C) (t : ℕ → C) (h0 : t 0 = x) (hs : ∀ k : ℕ, t (k + 1) = meet (t k) x) :
    ∀ k : ℕ, W (t k) = 0 := by
  have e1 : meet x x = t 1 := by rw [hs 0, h0]
  have hrec : ∀ k : ℕ, W (t (k + 1 + 1)) =
      2 * W (t (k + 1)) - W (t k) + (W (t 1) - 2 * W x) := by
    intro k
    have h1 := h (t k) x x
    rw [← hs k, ← hs (k + 1), e1] at h1
    linarith
  have hcl : ∀ k : ℕ,
      2 * W (t k) = 2 * W x + 2 * (k : ℤ) * (W (t 1) - W x)
          + (k : ℤ) * ((k : ℤ) - 1) * (W (t 1) - 2 * W x)
      ∧ 2 * W (t (k + 1)) = 2 * W x + 2 * ((k : ℤ) + 1) * (W (t 1) - W x)
          + ((k : ℤ) + 1) * (k : ℤ) * (W (t 1) - 2 * W x) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [h0]; push_cast; ring
      · push_cast; ring
    | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨?_, ?_⟩
      · push_cast
        linear_combination ih2
      · have hr := hrec k
        push_cast
        linear_combination 2 * hr + 2 * ih2 - ih1
  obtain ⟨n, m, hne, heq⟩ :=
    on_finitely_many_held_states_some_two_tallies_of_different_size_are_held_alike t
  have heq1 : t (n + 1) = t (m + 1) := by rw [hs, hs, heq]
  have hW : W (t m) = W (t n) := by rw [heq]
  have hW1 : W (t (m + 1)) = W (t (n + 1)) := by rw [heq1]
  have hmn : (m : ℤ) - (n : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  have hA : ((m : ℤ) - (n : ℤ)) *
      (2 * (W (t 1) - W x) + ((m : ℤ) + (n : ℤ) - 1) * (W (t 1) - 2 * W x)) = 0 := by
    linear_combination -(hcl m).1 + (hcl n).1 + 2 * hW
  have hB : ((m : ℤ) - (n : ℤ)) *
      (2 * (W (t 1) - W x) + ((m : ℤ) + (n : ℤ) + 1) * (W (t 1) - 2 * W x)) = 0 := by
    linear_combination -(hcl m).2 + (hcl n).2 + 2 * hW1
  have hA' := (mul_eq_zero.mp hA).resolve_left hmn
  have hB' := (mul_eq_zero.mp hB).resolve_left hmn
  have hd : W (t 1) - 2 * W x = 0 := by linarith
  have he : W (t 1) - W x = 0 := by
    rw [hd] at hA'
    linarith
  have hx0 : W x = 0 := by linarith
  intro k
  have h2 : 2 * W (t k) = 0 := by
    linear_combination (hcl k).1 + 2 * (k : ℤ) * he + (k : ℤ) * ((k : ℤ) - 1) * hd + 2 * hx0
  linarith

end APFSib.TallyInOneContext
