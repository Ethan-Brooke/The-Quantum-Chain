/-
name: APFVoid_TheProductAsAnAdditiveAnswerDifferencesOfListsOfOneLengthAndWhatItIsToTellProductsApart
title: The product as an additive answer, differences of lists of one length, and what it is to tell products apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: definitions only.
statement: in words.
 1. product, realPart, imagPart, det: the product as an additive answer, its two parts, and the two-by-two determinant.
 2. balanced: a difference of two lists of one length. Un, V, W: three of them. recovers: the answer tells different products apart on lists of one length.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSumOfAListOfHeldPairs
import Theorems.Thm_APFVoid_on_equal_sums_of_fewer_than_four_held_pairs_that_answer_still_gives_the_product_and_four_is_the_first_number_at_which_it_does_not

set_option autoImplicit false

namespace Astra.ExchangeMates316.Families

open APFSib.JointSheets Seeker.Keep233

abbrev Pairs := List (Signs × Signs)

def product : JointM →+ GaussianInt where
  toFun := productReading
  map_zero' := by apply Zsqrtd.ext <;> simp [productReading]
  map_add' A B := by apply Zsqrtd.ext <;> simp [productReading] <;> ring

def realPart : GaussianInt →+ ℤ where
  toFun := Zsqrtd.re
  map_zero' := rfl
  map_add' _ _ := rfl

def imagPart : GaussianInt →+ ℤ where
  toFun := Zsqrtd.im
  map_zero' := rfl
  map_add' _ _ := rfl

def balanced (A : JointM) := ∃ l r : Pairs, l.length = r.length ∧ rawSum l - rawSum r = A

def Un := rawPair leftSign rightSign - rawPair leftSign (false,true)

def V := rawPair leftSign leftSign - rawPair leftSign oppositeSign

def W := rawPair (spin leftSign) rightSign - rawPair (spin rightSign) leftSign

def recovers (R : JointM →+ GaussianInt) :=
  ∀ l r : Pairs, l.length=r.length → R (rawSum l) = R (rawSum r) → product (rawSum l) = product (rawSum r)

def det (a b : GaussianInt) := a.re*b.im - a.im*b.re

end Astra.ExchangeMates316.Families
