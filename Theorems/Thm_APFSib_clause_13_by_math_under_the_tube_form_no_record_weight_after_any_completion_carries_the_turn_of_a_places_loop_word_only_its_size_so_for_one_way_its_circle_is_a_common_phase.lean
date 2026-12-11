/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_clause_13_by_math_under_the_tube_form_no_record_weight_after_any_completion_carries_the_turn_of_a_places_loop_word_only_its_size_so_for_one_way_its_circle_is_a_common_phase
title: K3's clause 13 (an occupied smooth recombining Held germ) by math, for one way under the tube form. Every list of steps through any links commutes with multiplying both parts of every number by a + bi, and such a multiplication multiplies every record weight by a squared plus b squared. So a place's loop word, run any number of times before any list of steps, multiplies every record weight that list leaves, at every place and on either side, by five to that number: no record weight after any completion carries the loop's turn, only its size. Any two numbers of repeats leave every pair of record weights in the same ratio. For one way the circle of clause 18 is a common phase that no record weight sees
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 15:24 Pacific: "Proceed", to this seat's remaining items after step 2
 one way (clause 13's recombination reading among them). Paper 5 Supplement v7.33, Q4: "Nontriviality from
 recombination" (two paths told apart by a declared record readout after an admissible completion), and the
 operational quotient F_H on which the effective group is defined (lines 1561 to 1625); K3's clause 24,
 common-phase record-nullity. This seat's file of 15:21 (a loop word at every place under the tube form).
status: Theorems about the SUPPLIED world of record under the tube form, one way. No declared input is used.
 Nothing is derived from the inputs.
statement: in words.
 1. Multiplying both parts by a + bi passes through the relay, the choice of parts, every turn, the making, the
    common quarter turn and a number held at one place; so every list of steps through any links commutes with it.
 2. It multiplies the weight of either part by a squared plus b squared; for 2 plus or minus i that is five.
 3. So, from a number held at a place on the side with the axis, the place's loop word j times over and then any
    list of steps leaves at every place, on either side, five to the j times the weight the list alone leaves.
 4. So any two numbers of repeats leave every pair of record weights, after any two lists, in the same ratio.
 5. The theorem of record: at every place the repeats carry distinct turns that come near every turn (the file of
    15:21), and yet every record weight after any completion is five to the number of repeats times what it is
    without them.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K3, or any of its clauses, is discharged. Nothing here is a gauge group or a field.
-/
import Theorems.Thm_APFSib_under_the_tube_form_at_every_place_a_loop_word_turns_the_part_with_the_axis_by_two_plus_or_minus_i_so_clauses_16_to_20_and_J_hold_at_every_place_for_one_way
set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.Mirror APFOne.TubeForm

namespace APFSib.TubeLoops

theorem mulBy_relay (a b : ℤ) (q : Num4) :
    APFPaper6.MarkWorld.relay (mulBy a b q) = mulBy a b (APFPaper6.MarkWorld.relay q) := by
  simp only [APFPaper6.MarkWorld.relay, mulBy]
  ext <;> simp <;> ring

theorem mulBy_trueFrom (a b : ℤ) (q1 q2 : Num4) :
    trueFrom (mulBy a b q1) (mulBy a b q2) = mulBy a b (trueFrom q1 q2) := by
  simp only [trueFrom, mulBy]

theorem mulBy_iPow (a b : ℤ) (n : ZMod 4) (q : Num4) : mulBy a b (iPow n q) = iPow n (mulBy a b q) :=
  commutes_with_iPow (mulBy a b) (mulBy_iTurn a b) n q

theorem mulBy_zero (a b : ℤ) : mulBy a b ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ := by
  simp [mulBy]

theorem mulBy_partOn (a b : ℤ) (s : Bool) (q : Num4) :
    APFPaper6.MarkWorld.partOn s (mulBy a b q) = mulBy a b (APFPaper6.MarkWorld.partOn s q) := by
  cases s <;> simp [APFPaper6.MarkWorld.partOn, mulBy]

theorem tickThrough_mulBy (a b : ℤ) (k : Fin 3) (lnk : V3 → ZMod 4) (ψ : V3 → Num4) :
    tickThrough k lnk (fun p => mulBy a b (ψ p)) = fun p => mulBy a b (tickThrough k lnk ψ p) := by
  funext p
  simp only [tickThrough, mulBy_relay, ← mulBy_iPow, mulBy_trueFrom]

theorem makeAt_mulBy (a b : ℤ) (q : V3) (s : Bool) (ψ : V3 → Num4) :
    APFOne.AtAPlace.makeAt q s (fun p => mulBy a b (ψ p)) = fun p => mulBy a b (APFOne.AtAPlace.makeAt q s ψ p) := by
  funext p
  simp only [APFOne.AtAPlace.makeAt, onlyAt, mulBy_partOn]
  split_ifs
  · rfl
  · rw [mulBy_zero]

theorem a_list_of_steps_through_any_links_commutes_with_multiplying_both_parts (a b : ℤ)
    (L : APFOne.Quarter.LinksQ) (l : List OneStep) :
    ∀ ψ : V3 → Num4, runThrough L l (fun p => mulBy a b (ψ p)) = fun p => mulBy a b (runThrough L l ψ p) := by
  induction l with
  | nil => intro ψ; rfl
  | cons st l ih =>
    intro ψ
    cases st with
    | tick k => simp only [runThrough]; rw [tickThrough_mulBy, ih]
    | make q s => simp only [runThrough]; rw [makeAt_mulBy, ih]
    | knock =>
      simp only [runThrough]
      rw [show (fun p => iTurn (mulBy a b (ψ p))) = fun p => mulBy a b (iTurn (ψ p)) by
        funext p; rw [mulBy_iTurn], ih]

theorem the_weight_of_a_part_multiplied_by_a_plus_b_i (a b : ℤ) (s : Bool) (q : Num4) :
    weight (APFPaper6.MarkWorld.partOn s (mulBy a b q)) = (a ^ 2 + b ^ 2) * weight (APFPaper6.MarkWorld.partOn s q) := by
  cases s <;> simp [APFPaper6.MarkWorld.partOn, mulBy, weight] <;> ring

theorem onlyAt_mulBy (a b : ℤ) (p : V3) (w : Num4) :
    onlyAt p (mulBy a b w) = fun q => mulBy a b (onlyAt p w q) := by
  funext q
  simp only [onlyAt]
  split_ifs
  · rfl
  · rw [mulBy_zero]

theorem turnSign_sq (p : V3) : (2 : ℤ) ^ 2 + turnSign p ^ 2 = 5 := by
  rcases turnSign_cases p with h | h <;> rw [h] <;> norm_num

theorem after_j_loops_any_list_leaves_five_to_the_j_times_every_record_weight (p : V3) (j : ℕ) (w : Num4)
    (l : List OneStep) (s : Bool) (q : V3) :
    weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks l (onlyAt p ((mulBy 2 (turnSign p))^[j] w)) q)) =
      5 ^ j * weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks l (onlyAt p w) q)) := by
  induction j generalizing w with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih, onlyAt_mulBy,
      a_list_of_steps_through_any_links_commutes_with_multiplying_both_parts,
      the_weight_of_a_part_multiplied_by_a_plus_b_i, turnSign_sq, pow_succ]
    ring

/-- Clause 13 by math: a place's loop word, run any number of times before any list of steps, multiplies every
record weight that list leaves, at every place and on either side, by five to that number. So no record weight
after any completion carries the turn of the loop: only its size. -/
theorem no_record_weight_after_any_completion_carries_the_turn_of_a_places_loop_word (p : V3) (j : ℕ) (v : Num4)
    (l : List OneStep) (s : Bool) (q : V3) :
    weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks (wordPowAt p j ++ l)
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) =
      5 ^ j * weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks l
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) := by
  rw [APFSib.Holonomy.runThrough_append, at_every_place_the_loop_word_n_times_over_multiplies_n_times,
    after_j_loops_any_list_leaves_five_to_the_j_times_every_record_weight]


/-- So any two numbers of repeats leave every pair of record weights after any lists in the same ratio. -/
theorem any_two_numbers_of_loops_leave_every_pair_of_record_weights_in_the_same_ratio (p : V3) (j j' : ℕ)
    (v : Num4) (l l' : List OneStep) (s s' : Bool) (q q' : V3) :
    weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks (wordPowAt p j ++ l)
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) *
      weight (APFPaper6.MarkWorld.partOn s' (runThrough tubeFormLinks (wordPowAt p j' ++ l')
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q')) =
    weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks (wordPowAt p j' ++ l)
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) *
      weight (APFPaper6.MarkWorld.partOn s' (runThrough tubeFormLinks (wordPowAt p j ++ l')
        (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q')) := by
  simp only [no_record_weight_after_any_completion_carries_the_turn_of_a_places_loop_word]
  ring

open Complex in
/-- The theorem of record: at every place the loop word's repeats carry distinct turns, which come near every turn,
yet every pair of record weights after any completion stands in the same ratio whatever the number of repeats. -/
theorem at_every_place_the_loops_circle_is_a_common_phase_no_record_weight_sees (p : V3) :
    let u := if turnSign p = 1 then APFSib.ThreeFourFive.z else (starRingEnd ℂ) APFSib.ThreeFourFive.z
    (∀ n m : ℕ, u ^ n = u ^ m → n = m) ∧
    (∀ (phi eps : ℝ), 0 < eps → ∃ n : ℕ, ‖u ^ n - exp (phi * I)‖ < eps) ∧
    (∀ (j : ℕ) (v : Num4) (l : List OneStep) (s : Bool) (q : V3),
      weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks (wordPowAt p j ++ l)
          (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q)) =
        5 ^ j * weight (APFPaper6.MarkWorld.partOn s (runThrough tubeFormLinks l
          (onlyAt p (APFPaper6.MarkWorld.partOn true v)) q))) := by
  intro u
  exact ⟨distinct_whole_number_counts_of_a_places_turn_are_distinct p,
    (the_turn_of_a_place_is_on_the_circle_and_its_whole_number_counts_come_near_every_turn p).2,
    no_record_weight_after_any_completion_carries_the_turn_of_a_places_loop_word p⟩

end APFSib.TubeLoops
