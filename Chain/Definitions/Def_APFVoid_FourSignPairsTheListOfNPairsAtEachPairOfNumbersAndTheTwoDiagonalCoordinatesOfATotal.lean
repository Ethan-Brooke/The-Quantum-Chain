/-
name: APFVoid_FourSignPairsTheListOfNPairsAtEachPairOfNumbersAndTheTwoDiagonalCoordinatesOfATotal
title: Four sign pairs, the list of n pairs at each pair of numbers, and the two diagonal coordinates of a total
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original joint can keep of finite sums, Closet c1c7d4b32, void/joint-finish-316-363, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. ne, se, nw, sw: four settings of one held pair. Offer, Index, lists: a list of n of them for each pair of numbers up to n.
 2. diag, D, atOne: the real part and the imaginary part added, or taken away, of a total and of one pair.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheProductAsAnAdditiveAnswerDifferencesOfListsOfOneLengthAndWhatItIsToTellProductsApart
import Theorems.Thm_APFVoid_one_additive_whole_number_answer_that_tells_different_products_apart_on_every_two_sums_of_one_length_reads_the_two_turns_alike

set_option autoImplicit false

namespace Astra.JointTotals316

open Seeker.Keep233

open Astra.ExchangeMates316 Astra.ExchangeMates316.Families

abbrev Offer := Signs × Signs

abbrev Index (n : ℕ) := Fin (n+1) × Fin (n+1)

/-- Each of these four contributions is one of Keep233.sixteen's sign pairs. -/
def ne : Offer := (leftSign,rightSign)

def se : Offer := (leftSign,leftSign)

def nw : Offer := (leftSign,oppositeSign)

def sw : Offer := (leftSign,(false,true))

def lists (n : ℕ) (p : Index n) : Pairs :=
  let i := p.1.val
  let j := p.2.val
  let h := min i j
  List.replicate h ne ++ List.replicate (i-h) se ++
    List.replicate (j-h) nw ++ List.replicate (n-max i j) sw

def diag (pos : Bool) : GaussianInt →+ ℤ := if pos then realPart+imagPart else realPart-imagPart

def D (d : Bool) (l : Pairs) := diag d (product (rawSum l))

def atOne (d : Bool) (t : Offer) := diag d (product (rawPair t.1 t.2))

end Astra.JointTotals316
