/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_read_as_chain_numbers_a_member_of_the_quarter_turn_ring_is_a_fixed_number_turned_its_count_the_turn_is_the_chains_the_count_is_read_off_and_a_member_reaches_only_four_numbers
title: Read as chain numbers, a member of the quarter-turn ring is a fixed number turned its count; the turn is the
 chain's, the count is read off, and a member reaches only four numbers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 09:43 ("continue to push at any remaining limits"). The limit: a member of the
 quarter-turn ring is a bare count of quarter turns. The chain's quarter turn of a number is APFSib.Links.iPow
 (Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace); iTurn_apply and iPow_add are on file
 (Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_plac...).
status: theorems on supplied definitions. Research under record 196; no count change.
statement: in words. Read member j as a fixed number turned its count of quarter turns, the links as they are.
 1. (iPow_one_two_three) The chain's quarter turn taken one, two and three times, part by part.
 2. (a_turn_by_counts_read_as_numbers_is_the_chains_turn) The ring's turn by counts, read as numbers, is the
    chain's turn at each member with the chain's rule on the links.
 3. (where_the_fixed_number_is_not_nought_the_count_is_read_off_the_number) So, for a fixed number other than
    nought, reading as numbers loses nothing: the count, and with it the strings, is read off.
 4. (where_the_fixed_number_is_not_nought_a_member_reaches_only_four_numbers) Twice the fixed number is not
    reached: the chain's number at a place is a count of the ring exactly when it is one of four.
note: What it shows. The ring of quarter turns is the chain's turn and link rule restricted to fields whose number
 at each member is a unit times one fixed number, as the held number (1 + i) times a power of i (row 1541). What it
 does not show: that a member's number must be such a unit times a fixed one.
 No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheTwoMovesAsWiresOfTheModulatorInWordFormTheStatesTheyReachTheRestsAndEAndTheQuarterTurnRingReadAsChainNumbers
import Theorems.Thm_APFSib_on_both_rings_turns_carry_one_state_to_another_exactly_when_their_strings_agree_so_the_causal_states_are_the_orbits_and_every_reading_every_turn_keeps_is_read_off_the_strings
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

namespace APFSib.QuarterTurnRing

open APFPaper6.TurnRule3 APFSib.Links

/-- 1. The chain's quarter turn one, two and three times. -/
theorem iPow_one_two_three (q : Num4) :
    iPow 1 q = ⟨-q.x, q.r, -q.z, q.y⟩ ∧ iPow 2 q = ⟨-q.r, -q.x, -q.y, -q.z⟩ ∧
      iPow 3 q = ⟨q.x, -q.r, q.z, -q.y⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · show iTurn q = _
    exact iTurn_apply q
  · show iTurn (iTurn q) = _
    simp only [iTurn_apply]
  · show iTurn (iTurn (iTurn q)) = _
    simp only [iTurn_apply, neg_neg]

theorem the_quarter_turn_by_each_count (q : Num4) (c : ZMod 4) :
    iPow c q = if c.val = 0 then q else if c.val = 1 then ⟨-q.x, q.r, -q.z, q.y⟩
      else if c.val = 2 then ⟨-q.r, -q.x, -q.y, -q.z⟩ else ⟨q.x, -q.r, q.z, -q.y⟩ := by
  obtain ⟨e1, e2, e3⟩ := iPow_one_two_three q
  fin_cases c
  · rfl
  · exact e1
  · exact e2
  · exact e3

/-- 2. The ring's turn by counts, read as numbers, is the chain's turn and its rule on the links. -/
theorem a_turn_by_counts_read_as_numbers_is_the_chains_turn (ψ0 : Num4) (g : Fin 3 → ZMod 4) (x : QS) :
    asNumbers ψ0 (qturnBy g x) = chainTurnBy g (asNumbers ψ0 x) := by
  refine Prod.ext (funext fun j => ?_) rfl
  show iPow (x.1 j + g j) ψ0 = iPow (g j) (iPow (x.1 j) ψ0)
  rw [add_comm, iPow_add]

/-- 3. For a fixed number other than nought, the count is read off the number. -/
theorem where_the_fixed_number_is_not_nought_the_count_is_read_off_the_number (ψ0 : Num4)
    (h : ψ0 ≠ ⟨0, 0, 0, 0⟩) (a b : ZMod 4) (hab : iPow a ψ0 = iPow b ψ0) : a = b := by
  obtain ⟨r, x, y, z⟩ := ψ0
  have hne : ¬ (r = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0) := by
    rintro ⟨rfl, rfl, rfl, rfl⟩
    exact h rfl
  rw [the_quarter_turn_by_each_count, the_quarter_turn_by_each_count] at hab
  apply ZMod.val_injective
  have ha : a.val < 4 := ZMod.val_lt a
  have hb : b.val < 4 := ZMod.val_lt b
  generalize a.val = m at hab ha ⊢
  generalize b.val = n at hab hb ⊢
  interval_cases m <;> interval_cases n <;> simp at hab ⊢ <;> omega

/-- So reading as numbers loses nothing. -/
theorem where_the_fixed_number_is_not_nought_reading_as_numbers_loses_nothing (ψ0 : Num4)
    (h : ψ0 ≠ ⟨0, 0, 0, 0⟩) : Function.Injective (asNumbers ψ0) := by
  intro x y hxy
  have h1 := congrArg Prod.fst hxy
  have h2 := congrArg Prod.snd hxy
  refine Prod.ext (funext fun j => ?_) h2
  exact where_the_fixed_number_is_not_nought_the_count_is_read_off_the_number ψ0 h _ _ (congrFun h1 j)

/-- 4. Twice the fixed number is reached by no count. -/
theorem where_the_fixed_number_is_not_nought_a_member_reaches_only_four_numbers (ψ0 : Num4)
    (h : ψ0 ≠ ⟨0, 0, 0, 0⟩) (c : ZMod 4) : iPow c ψ0 ≠ ⟨2 * ψ0.r, 2 * ψ0.x, 2 * ψ0.y, 2 * ψ0.z⟩ := by
  obtain ⟨r, x, y, z⟩ := ψ0
  have hne : ¬ (r = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0) := by
    rintro ⟨rfl, rfl, rfl, rfl⟩
    exact h rfl
  intro hc
  rw [the_quarter_turn_by_each_count] at hc
  have hcl : c.val < 4 := ZMod.val_lt c
  generalize c.val = m at hc hcl
  interval_cases m <;> simp at hc <;> omega

end APFSib.QuarterTurnRing
