/-
name: APFVoid_every_list_of_n_held_sign_pairs_has_one_of_those_product_totals_so_there_are_exactly_n_plus_one_squared
title: Every list of n held sign pairs has one of those product totals, so there are exactly n plus one squared
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original joint can keep of finite sums, Closet c1c7d4b32, void/joint-finish-316-363, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. countCoord: each diagonal coordinate of a list's total is four times a count less twice the length.
 2. allTotals: so the total of any list is that of one of the lists of the last theorem of its length.
note: With different, of the same packet, the number of totals is (n+1) times (n+1). No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_HowManyPairsOfAListRaiseADiagonalCoordinate
import Theorems.Thm_APFVoid_lists_of_n_held_sign_pairs_reach_at_least_n_plus_one_squared_different_product_totals
import Definitions.Def_APFVoid_FourSignPairsTheListOfNPairsAtEachPairOfNumbersAndTheTwoDiagonalCoordinatesOfATotal

set_option autoImplicit false

namespace Astra.JointTotals316

open Astra.ExchangeMates316 Astra.ExchangeMates316.Families

theorem countCoord (d : Bool) (l : Pairs) : D d l = 4*(upCount d l:ℤ) - 2*(l.length:ℤ) := by
  induction l with
  | nil => simp [upCount,D,rawSum]
  | cons t l ih =>
    have k : atOne d t=2 ∨ atOne d t= -2 :=
      (show ∀ d t, atOne d t=2 ∨ atOne d t= -2 from by decide) d t
    have step : D d (t::l) = atOne d t+D d l := by
      rcases t with ⟨a,b⟩
      simp [D,atOne,rawSum,map_add]
    rw [step,ih]
    unfold upCount
    rcases k with h|h <;> simp [h] <;> omega

theorem allTotals (l : Pairs) : ∃ p : Index l.length,
    product (rawSum l) = product (rawSum (lists l.length p)) := by
  let idx (d : Bool) : Fin (l.length+1) := ⟨upCount d l, Nat.lt_succ_of_le (List.countP_le_length)⟩
  let p : Index l.length := (idx true,idx false)
  have h (b : Bool) : D b l = D b (lists l.length p) := by
    rw [countCoord,coordinates]; cases b <;> rfl
  have a := h true
  have b := h false
  let y := product (rawSum l)
  let z := product (rawSum (lists l.length p))
  change y.re+y.im=z.re+z.im at a
  change y.re-y.im=z.re-z.im at b
  refine ⟨p,Zsqrtd.ext ?_ ?_⟩
  · change y.re=z.re; omega
  · change y.im=z.im; omega

end Astra.JointTotals316
