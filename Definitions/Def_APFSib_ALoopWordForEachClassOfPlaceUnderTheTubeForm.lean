/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_ALoopWordForEachClassOfPlaceUnderTheTubeForm
title: Under the tube form, a loop word of one way for each of the four classes of place, the word for any place moved from its class, its repeats, the sign of its turn, and a way's number with both parts multiplied by a + bi
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 14:58 Pacific: "Proceed : this is his plan", of the builder's split for Amendment C's
 step 2 (MSG_085 of the builder, 14:55): this seat types the one-way part at the tube form, a loop word per class.
 The builder's pass 249 (Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace:
 tubeFormLinks, vadd, vsub, moveWord, classOf). This seat's script of 14:33 (the words per class).
status: SUPPLIED definition. Nothing is derived from the inputs.
statement: in words.
 1. mulBy a b q: a way's number with each of its two parts multiplied by a + bi.
 2. shapeA c m: the making at c with the axis, nine ticks, the making at m with the axis, three ticks, and the
    making at c with the axis. shapeB c m: the same with three ticks first and nine after.
 3. word00, word10, word01, word11: the loop word of each class: shapeB from (0, 0, 0) through (1, -1, 1);
    shapeA from (1, 0, 0) through (0, -1, -1); shapeB from (0, 1, 0) through (1, 2, 1); shapeA from (1, 1, 0)
    through (0, 2, 1). Each has twelve ticks, so each ends in the context it began in.
 4. classWord c: the loop word of the class whose first two coordinates are those of c taken modulo two.
 5. wordAt p: the loop word of p's class, with every making moved from the class to p.
 6. wordPowAt p n: that word n times over.
 7. turnSign p: minus one where the first two coordinates of p have the same parity, one where they differ.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFSib_ALoopWordOfOneWayInTheOneWorldOfRecordAndWhatItDoesToThePartWithTheAxisAtTheOrigin
import Definitions.Def_APFOne_TheTubeFormItsLinksAPlaceMovedAFieldMovedAWordMovedAndTheWeightAWordLeavesAtAnyPlace

set_option autoImplicit false
open APFPaper6.TurnRule3 APFOne.Mirror APFSib.Holonomy APFOne.TubeForm

namespace APFSib.TubeLoops

/-- 1. Both parts multiplied by `a + b i`. -/
def mulBy (a b : ℤ) (q : Num4) : Num4 :=
  ⟨a * q.r - b * q.x, b * q.r + a * q.x, a * q.y - b * q.z, b * q.y + a * q.z⟩

/-- 2. Nine ticks first, then three. -/
def shapeA (c m : V3) : List OneStep :=
  [.make c true] ++ nineTicks ++ [.make m true] ++ threeTicks ++ [.make c true]

/-- 2. Three ticks first, then nine. -/
def shapeB (c m : V3) : List OneStep :=
  [.make c true] ++ threeTicks ++ [.make m true] ++ nineTicks ++ [.make c true]

/-- 3. The loop word of the class (0, 0). -/
def word00 : List OneStep := shapeB ⟨0, 0, 0⟩ ⟨1, -1, 1⟩

/-- 3. The loop word of the class (1, 0). -/
def word10 : List OneStep := shapeA ⟨1, 0, 0⟩ ⟨0, -1, -1⟩

/-- 3. The loop word of the class (0, 1). -/
def word01 : List OneStep := shapeB ⟨0, 1, 0⟩ ⟨1, 2, 1⟩

/-- 3. The loop word of the class (1, 1). -/
def word11 : List OneStep := shapeA ⟨1, 1, 0⟩ ⟨0, 2, 1⟩

/-- 4. The loop word of a place's class. -/
def classWord (c : V3) : List OneStep :=
  if c.x % 2 = 0 then (if c.y % 2 = 0 then word00 else word01) else (if c.y % 2 = 0 then word10 else word11)

/-- 5. The loop word for any place, moved from its class. -/
def wordAt (p : V3) : List OneStep := moveWord (vsub p (classOf p)) (classWord (classOf p))

/-- 6. That word `n` times over. -/
def wordPowAt (p : V3) (n : ℕ) : List OneStep := (List.replicate n (wordAt p)).flatten

/-- 7. The sign of the turn of a place's loop word. -/
def turnSign (p : V3) : ℤ := if p.x % 2 = p.y % 2 then -1 else 1

end APFSib.TubeLoops
