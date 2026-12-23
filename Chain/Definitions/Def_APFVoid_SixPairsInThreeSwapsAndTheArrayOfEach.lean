/-
name: APFVoid_SixPairsInThreeSwapsAndTheArrayOfEach
title: Six pairs in three swaps, and the array of each
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, when a half turn of the original joint has a step of its own, Closet 77e41074e, void/knock-after-keeper-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Six, other: three pairs of things, each swapped with its partner. pair, matrix: the six held pairs that are left when exchange is forgotten, and their arrays.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFVoid_two_paid_histories_kept_with_the_sign_have_every_later_run_alike_just_when_that_one_answer_agrees_on_what_they_hold

set_option autoImplicit false

namespace Astra.DeliveredSquare316

open APFSib.JointSheets Astra.ExchangeMates316 Seeker.Keep233

abbrev Six := Fin 3 × Bool

def other (p : Six) : Six := (p.1,!p.2)

def pair (p : Six) : Signs × Signs :=
  let a : Signs := if p.1=2 then rightSign else leftSign
  let b : Signs := if p.1=0 then rightSign else if p.1=1 then leftSign else (false,true)
  (if p.2 then (!a.1,!a.2) else a,b)

def matrix (p : Six) := rawPair (pair p).1 (pair p).2

end Astra.DeliveredSquare316
