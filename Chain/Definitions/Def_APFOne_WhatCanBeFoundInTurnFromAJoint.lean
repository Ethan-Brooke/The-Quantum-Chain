/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_WhatCanBeFoundInTurnFromAJoint
title: What can be found in turn from a joint of two ways, read as what a record allows: the sides on which the first way can be found and then the second, with the joint at the one world's tie
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-26 21:46 Pacific: "Proceed with 1-3, Check that it works with quantum and gauge",
 to this seat's step 3: the same in the combined world. A direction. No ruling.
 Def_APFPaper6_TwoWaysAtAPlace (firstOpen, secondOpen, gainFirst, singlet). Def_APFPaper6_TheMarkOfThePair
 (tiedAt). Def_APFOne_TheSourceDataOfTheOneWorld (occ). Def_APFB06_JointByTheTie.
status: SUPPLIED definitions, and a reading open to the author: in the one world a side of a way is what
 can be gained, so the tie, taken as a record, allows the combinations of sides on which the first way can
 be found and then the second. This is the joint's own sense of a side; it is not the ledger's sense, in
 which a distinction reads whether a record is kept. The order, first way then second, is a choice; for
 the antisymmetric joint the other order allows the same combinations, which is not typed here.
statement: in words.
 1. Two: a side for each of the two ways; sideOfWay reads one of them.
 2. foundInTurn J allows a combination of sides when the first way can gain its side from J and the second
    can then gain its side from what that gain leaves.
 3. jointAtTheTie p0 is the joint the occupant's state holds at the place of the tie, both ways there.
 4. theTie is the occupant keeping the one record, the joint.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17).
-/
import Definitions.Def_APFOne_TheSourceDataOfTheOneWorld
import Definitions.Def_APFB06_JointByTheTie

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.ByTheTie

/-- 1. A side for each of the two ways. -/
abbrev Two : Type := Fin 2 → Bool

def sideOfWay : Fin 2 → Two → Bool := fun i x => x i

/-- 2. What the joint `J` allows: the first way can gain its side, and then the second can gain its. -/
def foundInTurn (J : APFPaper6.TwoWays.Joint2) : Unit → Two → Prop := fun _ x =>
  APFPaper6.TwoWays.firstOpen (x 0) J ∧
    APFPaper6.TwoWays.secondOpen (x 1) (APFPaper6.TwoWays.gainFirst (x 0) J)

/-- 3. The joint the occupant's state holds at the place of the tie. -/
noncomputable def jointAtTheTie (p0 : V3) : APFPaper6.TwoWays.Joint2 := (occ p0).1.2 p0 p0

/-- 4. The occupant keeping the one record, the joint. -/
def theTie : Finset Unit := {()}

end APFOne.ByTheTie
