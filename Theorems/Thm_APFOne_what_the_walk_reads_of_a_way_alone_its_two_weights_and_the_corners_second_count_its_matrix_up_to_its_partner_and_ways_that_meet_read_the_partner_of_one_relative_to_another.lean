/-
APF Foundation Ledger — theorem node (the builder, session EthanBrooke-01WrrBvu, 2026-12-14, pass 733; research, record 196)
name: APFOne_what_the_walk_reads_of_a_way_alone_its_two_weights_and_the_corners_second_count_its_matrix_up_to_its_partner_and_ways_that_meet_read_the_partner_of_one_relative_to_another
title: What the walk reads of a way alone: its two weights and the corner's second count, its matrix up to its
 partner; and ways that meet read the partner of one relative to another
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to the builder, 2026-12-14 12:43 Pacific: "test and derive - no ruling", of the question left by
 row 1593: whether ways that meet read the sign the partner turns over. Built on rows 1580, 1582, 1591 and 1593 and
 the grid world (tickField, onlyAt). Rulings used: B01; numbers add where ways meet (the author, 20 November 13:10
 HST).
status: PROVED (standard axioms). Statement 7 rests on its two premises, named in the note.
statement: in words.
 1. A tick goes with sums of fields and with the knock at every place.
 2. So does any run of ticks.
 3. The field a way alone at the origin leaves at a place, after any run of ticks, is an operation on its number.
 4. So every count of the walk from a way alone reads its number only through its matrix.
 5. A number's two weights fix the size of its corner: their product is the sum of the corner's two counts squared.
 6. Every count of the walk from a way alone, on every heading at every place after every run of ticks, agrees for
    two numbers exactly when their two weights and the corner's second count agree.
 7. With B01, the records of a way alone being the counts of the walk and nothing further, two numbers are one
    object exactly when those three agree: the matrix up to the partner.
 8. The partner goes with sums: the partner of ways met is the partners met.
 9. Ways that meet read the partner of one relative to another. (1, 1) and (i, 0) met at a place make (1 + i, 1);
    with the partner of the first alone they make (1 + i, minus 1), and one tick tells the two apart. With the
    partner of both, they make the partner of what they made, which no count tells apart.
note: What it shows. For a way alone, the walk reads exactly three counts: the two weights and the corner's second
 count (6). Its object is its matrix up to the partner (7), no finer and no coarser. Where ways meet, the partner of
 one relative to another is read (9); only a partner common to every way is not, since the partner goes with sums
 (8) and the walk keeps it (row 1593). So the world is read up to its matrix and one common partner, a turn of the
 whole that no record sees. The premises of 7: every record of a way alone is a count on a heading at a place after
 a run of ticks (N 120's "nothing further", with call 12 (b)), and every such count is a record. Nothing here says a
 weight or a count is a probability. Research row: not an installed count change (record 196). No lane. No claim
 that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1
 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_premise_P_holds_of_the_grids_own_coin_and_a_coin_meets_row_1581s_premises_just_when_it_is_the_relay_times_a_gaussian_number
import Theorems.Thm_APFOne_RK1s_converse_fails_for_a_way_alone_the_walk_keeps_a_partner_conjugated_with_the_part_against_turned_over_no_count_tells_them_apart_though_their_matrices_differ
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6.TwoWays APFOne.WalkPartner

namespace APFOne.WhatTheWalkReads

/-- 1. A tick goes with sums of fields. -/
theorem a_tick_goes_with_sums (k : Fin 3) (ψ φ : V3 → Num4) (x : V3) :
    tickField k (fun p => nadd (ψ p) (φ p)) x = nadd (tickField k ψ x) (tickField k φ x) := by
  simp only [tickField, APFOne.TheCoinCharacterized.the_relay_goes_with_sums]
  simp [nadd]

/-- 1. A tick goes with the knock at every place. -/
theorem a_tick_goes_with_the_knock (k : Fin 3) (ψ : V3 → Num4) (x : V3) :
    tickField k (fun p => quarter (ψ p)) x = quarter (tickField k ψ x) := by
  simp only [tickField]
  ext <;> simp [APFPaper6.MarkWorld.relay, quarter] <;> ring

/-- 2. So does any run of ticks. -/
theorem ticks_go_with_sums_and_the_knock (ks : List (Fin 3)) : ∀ (ψ φ : V3 → Num4) (x : V3),
    ticksAlong ks (fun p => nadd (ψ p) (φ p)) x = nadd (ticksAlong ks ψ x) (ticksAlong ks φ x) ∧
      ticksAlong ks (fun p => quarter (ψ p)) x = quarter (ticksAlong ks ψ x) := by
  induction ks with
  | nil => intro ψ φ x; exact ⟨rfl, rfl⟩
  | cons k ks ih =>
    intro ψ φ x
    have hs : (tickField k fun p => nadd (ψ p) (φ p)) = fun p => nadd (tickField k ψ p) (tickField k φ p) :=
      funext (a_tick_goes_with_sums k ψ φ)
    have hk : (tickField k fun p => quarter (ψ p)) = fun p => quarter (tickField k ψ p) :=
      funext (a_tick_goes_with_the_knock k ψ)
    constructor
    · show ticksAlong ks (tickField k fun p => nadd (ψ p) (φ p)) x = _
      rw [hs]; exact (ih (tickField k ψ) (tickField k φ) x).1
    · show ticksAlong ks (tickField k fun p => quarter (ψ p)) x = _
      rw [hk]; exact (ih (tickField k ψ) (tickField k ψ) x).2

/-- 3. The field a way alone leaves at a place after any run of ticks is an operation on its number. -/
theorem the_field_a_way_alone_leaves_is_an_operation_on_its_number (ks : List (Fin 3)) (x : V3) (q : Num4) :
    ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x =
      opOn (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 0, 0⟩) x) (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨0, 0, 1, 0⟩) x) q := by
  apply APFOne.TickRule.a_map_that_goes_with_sums_and_the_knock_is_an_operation_on_a_way
    (fun q => ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x)
  · intro p q
    have h : onlyAt ⟨0, 0, 0⟩ (nadd p q) = fun y => nadd (onlyAt ⟨0, 0, 0⟩ p y) (onlyAt ⟨0, 0, 0⟩ q y) := by
      funext y
      by_cases hy : y = ⟨0, 0, 0⟩ <;> simp [onlyAt, hy, nadd]
    show ticksAlong ks (onlyAt ⟨0, 0, 0⟩ (nadd p q)) x = _
    rw [h]
    exact (ticks_go_with_sums_and_the_knock ks _ _ x).1
  · intro q
    have h : onlyAt ⟨0, 0, 0⟩ (quarter q) = fun y => quarter (onlyAt ⟨0, 0, 0⟩ q y) := by
      funext y
      by_cases hy : y = ⟨0, 0, 0⟩ <;> simp [onlyAt, hy, quarter]
    show ticksAlong ks (onlyAt ⟨0, 0, 0⟩ (quarter q)) x = _
    rw [h]
    exact (ticks_go_with_sums_and_the_knock ks _ (onlyAt ⟨0, 0, 0⟩ q) x).2

/-- 4. So every count of the walk from a way alone reads its number only through its matrix. -/
theorem every_count_of_the_walk_from_a_way_alone_reads_it_only_through_its_matrix (ks : List (Fin 3)) (x : V3)
    (q q' : Num4) (h : APFOne.RankOne.ray q = APFOne.RankOne.ray q') :
    (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).r ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).x ^ 2 =
        (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).r ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).x ^ 2 ∧
      (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).y ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).z ^ 2 =
        (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).y ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).z ^ 2 := by
  rw [the_field_a_way_alone_leaves_is_an_operation_on_its_number ks x q,
    the_field_a_way_alone_leaves_is_an_operation_on_its_number ks x q']
  exact APFOne.RankOne.a_count_on_a_heading_after_any_operation_reads_the_number_only_through_its_matrix _ _ q q' h

/-- 5. A number's two weights fix the size of its corner: their product is the sum of the corner's two counts
squared. -/
theorem the_two_weights_fix_the_size_of_the_corner (q : Num4) :
    (q.r ^ 2 + q.x ^ 2) * (q.y ^ 2 + q.z ^ 2) = (q.r * q.y + q.x * q.z) ^ 2 + (q.x * q.y - q.r * q.z) ^ 2 := by
  ring

/-- 5. The place behind the place ahead is the place. -/
theorem behind_ahead (k : Fin 3) (p : V3) : behind k (ahead k p) = p := by
  fin_cases k <;> simp [ahead, behind]

/-- 6. **What the walk reads of a way alone.** Every count of the walk from a way alone, on every heading at every
place after every run of ticks, agrees for two numbers exactly when their two weights and the corner's second count
agree. -/
theorem what_the_walk_reads_of_a_way_alone (q q' : Num4) :
    (∀ (ks : List (Fin 3)) (x : V3),
      (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).r ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).x ^ 2 =
          (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).r ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).x ^ 2 ∧
        (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).y ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).z ^ 2 =
          (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).y ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).z ^ 2) ↔
    (q.r ^ 2 + q.x ^ 2 = q'.r ^ 2 + q'.x ^ 2 ∧ q.y ^ 2 + q.z ^ 2 = q'.y ^ 2 + q'.z ^ 2 ∧
      q.x * q.y - q.r * q.z = q'.x * q'.y - q'.r * q'.z) := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h [] ⟨0, 0, 0⟩
    obtain ⟨h3, -⟩ := h [0] (ahead 0 ⟨0, 0, 0⟩)
    simp only [ticksAlong, List.foldl, onlyAt, if_true] at h1 h2
    simp only [ticksAlong, List.foldl, tickField, behind_ahead, onlyAt, if_true] at h3
    obtain ⟨r1, -⟩ := APFOne.RankOne.the_relays_counts_read_the_matrixs_corner q
    obtain ⟨r1', -⟩ := APFOne.RankOne.the_relays_counts_read_the_matrixs_corner q'
    refine ⟨h1, h2, ?_⟩
    have := h3
    rw [r1, r1'] at this
    linarith
  · rintro ⟨a, b, c⟩ ks x
    have hsz := the_two_weights_fix_the_size_of_the_corner q
    have hsz' := the_two_weights_fix_the_size_of_the_corner q'
    have hre : (q.r * q.y + q.x * q.z) ^ 2 = (q'.r * q'.y + q'.x * q'.z) ^ 2 := by
      rw [a, b, c] at hsz; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hre with he | he
    · exact every_count_of_the_walk_from_a_way_alone_reads_it_only_through_its_matrix ks x q q'
        ((APFOne.RankOne.two_numbers_make_one_matrix_exactly_when_their_counts_one_and_two_at_a_time_agree
          q q').2 ⟨a, b, he, c⟩)
    · have hp := the_partner_turns_over_the_corners_first_count_only q
      have hray : APFOne.RankOne.ray (partner 0 q) = APFOne.RankOne.ray q' :=
        (APFOne.RankOne.two_numbers_make_one_matrix_exactly_when_their_counts_one_and_two_at_a_time_agree
          _ q').2 ⟨by rw [hp.1, a], by rw [hp.2.1, b], by rw [hp.2.2.1, he]; ring, by rw [hp.2.2.2, c]⟩
      obtain ⟨n1, n2⟩ := no_count_of_the_walk_tells_a_way_alone_from_its_partner q ks x
      obtain ⟨m1, m2⟩ := every_count_of_the_walk_from_a_way_alone_reads_it_only_through_its_matrix ks x
        (partner 0 q) q' hray
      exact ⟨n1.symm.trans m1, n2.symm.trans m2⟩

/-- 7. **The object of a way alone, exactly.** Say B01, and let the records be the counts of the walk (and nothing
further): every record is a count on a heading at a place after a run of ticks, and every such count is a record.
Then two numbers are one object exactly when their two weights and the corner's second count agree: the matrix up to
the partner. -/
theorem the_object_of_a_way_alone_is_its_matrix_up_to_its_partner {O Rk V : Type*} (obj : Num4 → O)
    (rec : Rk → O → V) (hB01 : ∀ o o' : O, (∀ k, rec k o = rec k o') → o = o')
    (hcounts : ∀ q q' : Num4, (∀ (ks : List (Fin 3)) (x : V3),
      (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).r ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).x ^ 2 =
          (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).r ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).x ^ 2 ∧
        (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).y ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).z ^ 2 =
          (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).y ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).z ^ 2) →
      ∀ k, rec k (obj q) = rec k (obj q'))
    (hrecords : ∀ q q' : Num4, (∀ k, rec k (obj q) = rec k (obj q')) → ∀ (ks : List (Fin 3)) (x : V3),
      (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).r ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).x ^ 2 =
          (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).r ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).x ^ 2 ∧
        (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).y ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q) x).z ^ 2 =
          (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).y ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ q') x).z ^ 2)
    (q q' : Num4) :
    obj q = obj q' ↔ (q.r ^ 2 + q.x ^ 2 = q'.r ^ 2 + q'.x ^ 2 ∧ q.y ^ 2 + q.z ^ 2 = q'.y ^ 2 + q'.z ^ 2 ∧
      q.x * q.y - q.r * q.z = q'.x * q'.y - q'.r * q'.z) := by
  constructor
  · intro h
    exact (what_the_walk_reads_of_a_way_alone q q').1 (hrecords q q' (fun k => by rw [h]))
  · intro h
    exact hB01 _ _ (hcounts q q' ((what_the_walk_reads_of_a_way_alone q q').2 h))

/-- 8. The partner goes with sums: the partner of two ways met is the two partners met. -/
theorem the_partner_goes_with_sums (n : ZMod 4) (p q : Num4) :
    partner n (nadd p q) = nadd (partner n p) (partner n q) := by
  ext <;> simp [partner, kp, cmul, cj, nadd] <;> ring

/-- 9. **Ways that meet read the sign of one relative to the other.** Let (1, 1) and (i, 0) meet at a place. With
the partner taken of the first alone, what they make is told apart by the walk from what they made; with the partner
taken of both, it is not. -/
theorem ways_that_meet_read_the_sign_of_one_relative_to_the_other :
    nadd ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩ = ⟨1, 1, 1, 0⟩ ∧ nadd (partner 0 ⟨1, 0, 1, 0⟩) ⟨0, 1, 0, 0⟩ = ⟨1, 1, -1, 0⟩ ∧
      (∃ (ks : List (Fin 3)) (x : V3),
        (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 1, 1, 0⟩) x).r ^ 2 + (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 1, 1, 0⟩) x).x ^ 2 ≠
          (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 1, -1, 0⟩) x).r ^ 2 +
            (ticksAlong ks (onlyAt ⟨0, 0, 0⟩ ⟨1, 1, -1, 0⟩) x).x ^ 2) ∧
      nadd (partner 0 ⟨1, 0, 1, 0⟩) (partner 0 ⟨0, 1, 0, 0⟩) = partner 0 (nadd ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, 0⟩) := by
  refine ⟨by simp [nadd], by ext <;> simp [nadd, partner, kp, cmul, cj, ph], ?_,
    (the_partner_goes_with_sums 0 _ _).symm⟩
  refine ⟨[0], ahead 0 ⟨0, 0, 0⟩, ?_⟩
  simp only [ticksAlong, List.foldl, tickField, behind_ahead, onlyAt, if_true]
  simp [APFPaper6.MarkWorld.relay]

end APFOne.WhatTheWalkReads
