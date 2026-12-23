/-
name: APFSib_WhatTwoWithTheSameWaysHoldAndTheTwoChangedOver
title: What two with the same ways hold, and the two changed over
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, the proposition in full, and two alike at one place, Closet 70ca4dd93 and 2584c4e32, 23 December 2026, on the author's words to him of 10:31, "i think we need to fully formalize our proposition first",
 and 10:40, "yes"; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Read: a number at each pair of ways. over, changedOver: the two changed over, in what is read and at the place. pair, madeAlike: a plain pair, and one with its change added or taken away. opposed: up with down less down
 with up.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Definitions.Def_APFSib_APlaceOfAnyThingsWithHeldRingsAtTheirWaysAStepOfEachAndWhatIsRead
import Theorems.Thm_APFSib_the_proposition_if_each_ring_at_a_place_of_two_is_a_way_of_everything_there_a_step_of_either_is_one_act_and_what_is_read_is_the_sum_of_its_pairs_and_no_ring_is_left_out

set_option autoImplicit false

namespace APFSib.TwoAlike

open APFSib.Proposition

variable {W : Type}

/-- what is read, a number at a way of the one with a way of the other -/
abbrev Read (W : Type) := W → W → GaussianInt

/-- the two changed over -/
def over (N : Read W) : Read W := fun i j => N j i

/-- The place with the names of the two changed over. The rings and their states are left alone. -/
def changedOver {Ring : Type} (P : Place (Fin 2) (fun _ => W) Ring) : Place (Fin 2) (fun _ => W) Ring where
  at_ r t := P.at_ r (if t = 0 then 1 else 0)

/-- one plain pair -/
def pair (x y : W → GaussianInt) : Read W := fun i j => x i * y j

/-- the pair with the two changed over, added or taken away -/
def madeAlike (s : GaussianInt) (x y : W → GaussianInt) : Read W := fun i j => x i * y j + s * (x j * y i)

/-- the opposed pair: up with down, less down with up -/
def opposed : Read (Fin 2) := fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

end APFSib.TwoAlike
