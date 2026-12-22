/-
name: APFBuilder_ThePairWithTheSecondEnteredAsItsWalkPartnerAndRunsOfTicksAndMakings
title: The pair with the second entered as its walk partner, and runs of ticks and makings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/600 (MSG builder 600), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. part: row 1593's partner of a way, on its whole field. opposite: the pair of one field with the partner of the other.
 2. Move, onJoint, onFirst, onSecond: a tick or a making of either way, on the joint field and on each way's own.
 3. size: the squared size of a heading's entry. afterTheMark: the pair's mark, then one tick of each way.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFOne_RK1s_converse_fails_for_a_way_alone_the_walk_keeps_a_partner_conjugated_with_the_part_against_turned_over_no_count_tells_them_apart_though_their_matrices_differ
import Theorems.Thm_APFSib_the_grid_of_two_ways_derived_from_the_grid_of_one_way_and_the_fold_on_every_pair_each_ways_tick_and_making_is_the_one_way_ones_on_its_own_field
import Definitions.Def_APFPaper6_TheMarkOfThePair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Builder.EitherPairing600

open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid

open APFPaper6.MarkGrid (tickField onlyAt)

open APFPaper6.MarkWorld (partOn)

open APFOne.WalkPartner

/-- The walk's partner of a way's whole field. -/
def part (m : ZMod 4) (b : V3 → Num4) : V3 → Num4 := fun x => partner (m + sOf x) (b x)

/-- The other pairing: the first field with the partner of the second. -/
def opposite (m : ZMod 4) (a b : V3 → Num4) : JField := pairF a (part m b)

/-- What the two ways can be made to do on the grid, one at a time. -/
inductive Move : Type
  | tick1 (k : Fin 3) | tick2 (k : Fin 3) | make1 (p : V3) (s : Bool) | make2 (q : V3) (s : Bool)

/-- A move on the joint field. -/
def onJoint : Move → JField → JField
  | .tick1 k, F => tickFirst k F
  | .tick2 k, F => tickSecond k F
  | .make1 p s, F => madeFirstF p s F
  | .make2 q s, F => madeSecondF q s F

/-- The same move on the first way's own field. -/
def onFirst : Move → (V3 → Num4) → (V3 → Num4)
  | .tick1 k, a => tickField k a
  | .make1 p s, a => onlyAt p (partOn s (a p))
  | _, a => a

/-- The same move on the second way's own field. -/
def onSecond : Move → (V3 → Num4) → (V3 → Num4)
  | .tick2 k, b => tickField k b
  | .make2 q s, b => onlyAt q (partOn s (b q))
  | _, b => b

/-- The squared size of the entry on heading `true` or `false` of a number. -/
def size (s : Bool) (b : Num4) : ℤ := if s then b.r ^ 2 + b.x ^ 2 else b.y ^ 2 + b.z ^ 2

/-- Both ways at the origin, the pair's mark made there on the side "same heading", then one tick of each way along
the first axis, read where both have gone ahead. -/
def afterTheMark (J : Joint2) : Joint2 :=
  tickFirst 0 (tickSecond 0 (onlyAtJ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ (gainPair true J))) ⟨1, 0, 0⟩ ⟨1, 0, 0⟩

end Builder.EitherPairing600
