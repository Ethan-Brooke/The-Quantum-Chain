/-
name: APFVoid_lists_of_n_held_sign_pairs_reach_at_least_n_plus_one_squared_different_product_totals
title: Lists of n held sign pairs reach at least n plus one squared different product totals
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original joint can keep of finite sums, Closet c1c7d4b32, void/joint-finish-316-363, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. length, coordinates: for each pair of numbers up to n there is a list of n held pairs, and the real part of its product total plus the imaginary part, and
    less it, are four times those numbers less twice n.
 2. different: so different pairs of numbers give different totals.
note: The lists are formal. No paid run that adds up a list is claimed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_FourSignPairsTheListOfNPairsAtEachPairOfNumbersAndTheTwoDiagonalCoordinatesOfATotal
import Theorems.Thm_APFVoid_one_additive_whole_number_answer_that_tells_different_products_apart_on_every_two_sums_of_one_length_reads_the_two_turns_alike
import Definitions.Def_APFVoid_TheProductAsAnAdditiveAnswerDifferencesOfListsOfOneLengthAndWhatItIsToTellProductsApart

set_option autoImplicit false

namespace Astra.JointTotals316

open Seeker.Keep233

open Astra.ExchangeMates316 Astra.ExchangeMates316.Families

theorem length (n : ℕ) (p : Index n) : (lists n p).length = n := by
  have a := p.1.isLt
  have b := p.2.isLt
  simp only [lists,List.length_append,List.length_replicate]
  omega

theorem add (d : Bool) (l r : Pairs) : D d (l++r) = D d l + D d r := by
  unfold D
  rw [Families.append,map_add,map_add]

theorem copies (d : Bool) (n : ℕ) (t : Offer) : D d (List.replicate n t) = (n:ℤ)*atOne d t := by
  induction n with
  | zero => simp [D,rawSum]
  | succ n ih =>
    rcases t with ⟨a,b⟩
    simp only [List.replicate_succ,rawSum,D,map_add] at ih ⊢
    rw [ih]
    unfold atOne
    push_cast
    ring

theorem coordinates (n : ℕ) (p : Index n) (d : Bool) :
    D d (lists n p) = 4*(if d then (p.1.val:ℤ) else (p.2.val:ℤ)) - 2*(n:ℤ) := by
  have a := p.1.isLt
  have b := p.2.isLt
  simp only [lists,add,copies]
  cases d <;> first
    | change _ * 2 + _ * (-2) + _ * 2 + _ * (-2) = 4*(p.2.val:ℤ)-2*(n:ℤ)
    | change _ * 2 + _ * 2 + _ * (-2) + _ * (-2) = 4*(p.1.val:ℤ)-2*(n:ℤ)
  all_goals
    rcases le_total p.1.val p.2.val with h|h
    · simp only [min_eq_left h,max_eq_right h,Nat.sub_self,Nat.cast_zero,Nat.cast_sub h,
        Nat.cast_sub (show p.2.val ≤ n by omega)]
      omega
    · simp only [min_eq_right h,max_eq_left h,Nat.sub_self,Nat.cast_zero,Nat.cast_sub h,
        Nat.cast_sub (show p.1.val ≤ n by omega)]
      omega

theorem different (n : ℕ) : Function.Injective (fun p : Index n => product (rawSum (lists n p))) := by
  intro p q h
  have a : D true (lists n p) = D true (lists n q) := congrArg (diag true) h
  have b : D false (lists n p) = D false (lists n q) := congrArg (diag false) h
  rw [coordinates,coordinates] at a b
  apply Prod.ext <;> apply Fin.ext <;> simp at a b <;> omega

end Astra.JointTotals316
