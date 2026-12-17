/-
APF Foundation Ledger — theorem node (Sib, 2026-12-16; research, record 196)
name: APFSib_a_making_where_its_side_is_closed_already_leaves_nought_so_the_makings_guard_changes_no_word_of_the_grid_at_a_pair_of_places_and_row_1570_stands_with_it
title: A making where its side is closed already leaves nought; so the making's guard changes no word of the grid at a
 pair of places, and row 1570 stands with it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-16 14:46 Pacific: "Do them all in order" (second of four: K4 onto the chain).
 Row 1570 (the grid's own words generate every move at a pair of places) sets aside the condition that a making runs
 only where its side is open; row 1586 (exit ii) types that condition on the grid of one way.
status: PROVED (standard axioms).
statement: in words. On the grid of two ways, a making by the first way at a place on a side runs only where that
 side is open; where it is not, it leaves the nought field (row 1570's definitions' note; row 1586 (5)).
 1. The first way's making, guarded by its side being open at some second place, leaves what the making leaves.
 2. The same, guarded joint by joint: at each pair of places the making runs only where its side is open there.
 3. The second way's making, guarded by its side being open at some first place, leaves what the making leaves.
 4. So a run of the first way whose makings are guarded leaves what the run leaves, from any axis and any field.
 5. So does a run of the second way.
 6. So every word of either way, read with its makings guarded, is that word: the guard changes none of row 1570's
    words, and its statements 7 to 11 (clause 28 at a pair of places, on the grid's own words) stand with it.
note: Why: a making keeps only the side it makes; where that side is closed it is nought, and nought is what the
 guard leaves. So the guard, read on the field, does no work. What it does do is on the records: a making that runs
 keeps a record (row 1586 (4)), and one that does not keeps none. The record half stays set aside here; that is
 the open question for a K4 end with records read (MSG Sib 535). The supplied joint and grid are not touched, nor
 the shared quarter turn clause 27 rests on. Research row: not an installed count change (record 196). No lane. No
 claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim
 that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_the_grids_own_words_ending_in_their_context_generate_every_move_at_a_pair_of_places_a_round_of_six_hops_returns_a_way_and_four_rounds_give_its_turn_there

set_option autoImplicit false

namespace APFSib.TheMakingsGuard

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFOne.TheK4Target APFOne.GridK4

open Classical in
/-- 1. The first way's making, guarded by its side being open at some second place, leaves what it leaves. -/
theorem the_first_ways_guarded_making_leaves_what_the_making_leaves (p : V3) (s : Bool) :
    (fun Ψ : JField => if (∃ q, gainFirst s (Ψ p q) ≠ zeroJ) then madeFirstF p s Ψ else fun _ _ => zeroJ) =
      madeFirstF p s := by
  funext Ψ p' q
  by_cases h : ∃ q, gainFirst s (Ψ p q) ≠ zeroJ
  · simp only [h, if_true]
  · simp only [h, if_false]
    simp only [not_exists, not_not] at h
    simp only [madeFirstF]
    split_ifs with hp
    · subst hp; rw [h q]
    · rfl

open Classical in
/-- 2. The first way's making, guarded joint by joint, leaves what it leaves. -/
theorem the_first_ways_making_guarded_joint_by_joint_leaves_what_the_making_leaves (p : V3) (s : Bool) :
    (fun (Ψ : JField) (p' q : V3) => if gainFirst s (Ψ p q) ≠ zeroJ then madeFirstF p s Ψ p' q else zeroJ) =
      madeFirstF p s := by
  funext Ψ p' q
  by_cases h : gainFirst s (Ψ p q) = zeroJ
  · rw [if_neg (not_not.mpr h)]
    simp only [madeFirstF]
    split_ifs with hp
    · subst hp; rw [h]
    · rfl
  · rw [if_pos h]

open Classical in
/-- 3. The second way's making, guarded by its side being open at some first place, leaves what it leaves. -/
theorem the_second_ways_guarded_making_leaves_what_the_making_leaves (q : V3) (t : Bool) :
    (fun Ψ : JField => if (∃ p, gainSecond t (Ψ p q) ≠ zeroJ) then madeSecondF q t Ψ else fun _ _ => zeroJ) =
      madeSecondF q t := by
  funext Ψ p q'
  by_cases h : ∃ p, gainSecond t (Ψ p q) ≠ zeroJ
  · simp only [h, if_true]
  · simp only [h, if_false]
    simp only [not_exists, not_not] at h
    simp only [madeSecondF]
    split_ifs with hq
    · subst hq; rw [h p]
    · rfl

open Classical in
/-- 4. A run of the first way with its makings guarded leaves what the run leaves. -/
theorem a_run_of_the_first_way_with_its_makings_guarded_leaves_what_the_run_leaves :
    ∀ (L : List (V3 × Bool)) (a : Fin 3) (Ψ : JField),
      (L.foldl (fun (st : Fin 3 × JField) (ps : V3 × Bool) =>
        (st.1 + 1, (fun Φ : JField => if (∃ q, gainFirst ps.2 (Φ ps.1 q) ≠ zeroJ) then madeFirstF ps.1 ps.2 Φ
          else fun _ _ => zeroJ) (tickFirst st.1 st.2))) (a, Ψ)).2 = walk1 a L Ψ := by
  intro L
  induction L with
  | nil => intro a Ψ; simp [walk1]
  | cons ps rest ih =>
    intro a Ψ
    rcases ps with ⟨p, s⟩
    have hm := congrFun (the_first_ways_guarded_making_leaves_what_the_making_leaves p s) (tickFirst a Ψ)
    simp only [List.foldl_cons]
    rw [hm, ih]
    rfl

open Classical in
/-- 5. A run of the second way with its makings guarded leaves what the run leaves. -/
theorem a_run_of_the_second_way_with_its_makings_guarded_leaves_what_the_run_leaves :
    ∀ (L : List (V3 × Bool)) (a : Fin 3) (Ψ : JField),
      (L.foldl (fun (st : Fin 3 × JField) (qt : V3 × Bool) =>
        (st.1 + 1, (fun Φ : JField => if (∃ p, gainSecond qt.2 (Φ p qt.1) ≠ zeroJ) then madeSecondF qt.1 qt.2 Φ
          else fun _ _ => zeroJ) (tickSecond st.1 st.2))) (a, Ψ)).2 = walk2 a L Ψ := by
  intro L
  induction L with
  | nil => intro a Ψ; simp [walk2]
  | cons qt rest ih =>
    intro a Ψ
    rcases qt with ⟨q, t⟩
    have hm := congrFun (the_second_ways_guarded_making_leaves_what_the_making_leaves q t) (tickSecond a Ψ)
    simp only [List.foldl_cons]
    rw [hm, ih]
    rfl

open Classical in
/-- 6. Every word of the first way, read with its makings guarded, is that word. -/
theorem every_word_of_the_first_way_read_with_its_makings_guarded_is_that_word (p : V3) (s : Bool) (a : Fin 3)
    (L : List (V3 × Bool)) :
    (fun Ψ : JField => (L.foldl (fun (st : Fin 3 × JField) (ps : V3 × Bool) =>
        (st.1 + 1, (fun Φ : JField => if (∃ q, gainFirst ps.2 (Φ ps.1 q) ≠ zeroJ) then madeFirstF ps.1 ps.2 Φ
          else fun _ _ => zeroJ) (tickFirst st.1 st.2)))
        (a, (fun Φ : JField => if (∃ q, gainFirst s (Φ p q) ≠ zeroJ) then madeFirstF p s Φ
          else fun _ _ => zeroJ) Ψ)).2) =
      fun Ψ => walk1 a L (madeFirstF p s Ψ) := by
  funext Ψ
  rw [the_first_ways_guarded_making_leaves_what_the_making_leaves p s,
    a_run_of_the_first_way_with_its_makings_guarded_leaves_what_the_run_leaves]

open Classical in
/-- 6. Every word of the second way, read with its makings guarded, is that word. -/
theorem every_word_of_the_second_way_read_with_its_makings_guarded_is_that_word (q : V3) (t : Bool) (a : Fin 3)
    (L : List (V3 × Bool)) :
    (fun Ψ : JField => (L.foldl (fun (st : Fin 3 × JField) (qt : V3 × Bool) =>
        (st.1 + 1, (fun Φ : JField => if (∃ p, gainSecond qt.2 (Φ p qt.1) ≠ zeroJ) then madeSecondF qt.1 qt.2 Φ
          else fun _ _ => zeroJ) (tickSecond st.1 st.2)))
        (a, (fun Φ : JField => if (∃ p, gainSecond t (Φ p q) ≠ zeroJ) then madeSecondF q t Φ
          else fun _ _ => zeroJ) Ψ)).2) =
      fun Ψ => walk2 a L (madeSecondF q t Ψ) := by
  funext Ψ
  rw [the_second_ways_guarded_making_leaves_what_the_making_leaves q t,
    a_run_of_the_second_way_with_its_makings_guarded_leaves_what_the_run_leaves]

end APFSib.TheMakingsGuard
