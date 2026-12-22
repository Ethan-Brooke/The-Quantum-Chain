/-
name: APFVoid_if_three_alike_are_told_from_one_opposite_member_the_records_of_first_pairs_must_have_five_kinds_that_a_third_member_can_tell_apart
title: If three alike are told from one opposite member, the records of first pairs must have five kinds that a third member can tell apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet 899029b9f, 10370df33 and 6286b42a1, astra/01a27746/join_deletion_235, 22 December 2026; research, carried under record 196, after the
 author's word to the builder of 10:22, "Add voids work". Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. fifth: take any receiver of three members. Let its full answers turn with the members, let a sign and its opposite leave the third, and let two
    of the opposite sign with one of the sign leave the opposite. If it tells three alike from one opposite member, then the first pairs AA, BB,
    their two opposites, and an opposite pair are five kinds, told apart by what a third member shows. How a receiver keeps its record is free.
 2. fiveExample: five are enough in the abstract. Count the four signs as 1, 2, 4 and 3 around five.
note: Void: five kinds, not five addresses; no bill follows. In fiveExample five alike come to nought. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_AQuarterTurnBackOnTheFourSignsAndTheFourSignsCountedAroundFive
import Theorems.Thm_APFVoid_on_the_paid_receiver_of_235_one_fixed_word_erases_a_pair_of_settings_beside_a_held_spectator_exactly_when_the_two_are_opposite
import Definitions.Def_APFVoid_TheSameFutureTheFixedWordThatErasesAPairAndTheWordThatOffersOneBesideASpectator

set_option autoImplicit false

namespace Astra.FifthPairRecord

open Seeker.Keep233 Seeker.Join235 Astra.JoinDeletion235

private theorem forwardBack (a : Signs) : spin (back a) = a := by
  rcases a with ⟨i,j⟩; cases i <;> cases j <;> rfl

private theorem orbit {X Y : Type*} (view : X → Y) (T : Y → Y) (e a b c d : X)
    (he : T (view e) = view e)
    (h1 : T (view a) = view b) (h2 : T (view b) = view c)
    (h3 : T (view c) = view d) (h4 : T (view d) = view a) (sep : view a ≠ view c) :
    Function.Injective (![view e,view a,view b,view c,view d] : Fin 5 → Y) := by
  intro i j eq
  fin_cases i <;> fin_cases j <;> first | rfl | (simp at eq; grind)

/-- One neutral pair and four doubled signs need five behaviorally distinct
    pair records if AAA has a different complete report from the singleton −A. -/
theorem fifth {X O : Type*} (P : Signs → Signs → X) (read : X → Signs → O)
    (one : Signs → O) (turn : O → O)
    (singletonTurn : ∀ s, one (spin s) = turn (one s))
    (tripleTurn : ∀ a b t, read (P (spin a) (spin b)) (spin t) = turn (read (P a b) t))
    (erasePair : ∀ t, read (P origin (negSign origin)) t = one t)
    (eraseLast : read (P (negSign origin) (negSign origin)) origin = one (negSign origin))
    (detectThree : read (P origin origin) origin ≠ one (negSign origin)) :
    let A := origin
    let B := spin A
    Function.Injective (![read (P A (negSign A)),read (P A A),read (P B B),
      read (P (negSign A) (negSign A)),read (P (negSign B) (negSign B))] : Fin 5 → Signs → O) := by
  let T (f : Signs → O) (s : Signs) := turn (f (back s))
  have move (a b : Signs) : T (read (P a b)) = read (P (spin a) (spin b)) := by
    funext s
    have h := tripleTurn a b (back s)
    rw [forwardBack] at h
    exact h.symm
  have fixed : T (read (P origin (negSign origin))) = read (P origin (negSign origin)) := by
    funext s
    change turn (read _ (back s)) = _
    rw [erasePair,erasePair,← singletonTurn,forwardBack]
  have ne : read (P origin origin) ≠ read (P (negSign origin) (negSign origin)) := by
    intro h
    exact detectThree ((congrFun h origin).trans eraseLast)
  exact orbit read T _ _ _ _ _ fixed (move _ _) (move (spin origin) (spin origin))
    (move (negSign origin) (negSign origin)) (move (negSign (spin origin)) (negSign (spin origin))) ne

theorem fiveExample :
    (∀ a : Signs, residue (spin a) = 2 * residue a ∧ residue a + residue (negSign a) = 0) ∧
    (∀ d : Fin 5, ∃ a b : Signs, residue a + residue b = d) ∧
    3 * residue origin ≠ residue (negSign origin) ∧ 5 * residue origin = 0 := by
  constructor
  · rintro ⟨i,j⟩; cases i <;> cases j <;> decide
  · decide

end Astra.FifthPairRecord
