/-
name: APFBuilder_TheCommonCornerForTheOppositePairingAndAJointWhollyOnOneSide
title: The common corner for the opposite pairing, and a joint wholly on one side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/600 (MSG builder 600), 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. nextOpp: both ways laid along the next axis in place, the second turned over.
 2. wholly: nothing on the other side of the pair's mark. alikePair: a pair alike along the reading axis.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheJointLaidAlongTheNextAxisBothWaysRelayedTheCommonCorner
import Definitions.Def_APFOne_TheWalkPartnerOfAWaysNumberBothPartsConjugatedAndKnockedThePartAgainstTurnedOverAndTicksAlongAListOfAxes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Builder.ThreeSides600

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.TheTieAlongTheAxes

open APFOne.WalkPartner (cj)

/-- The common corner where the second way's numbers enter turned over. -/
def nextOpp (J : Joint2) : Joint2 :=
  actFirst ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, -1⟩ (actSecond ⟨1, 0, 1, 0⟩ ⟨0, -1, 0, 1⟩ J)

/-- Wholly on a side: nothing on the other. -/
def wholly (s : Bool) (J : Joint2) : Prop := gainPair (!s) J = zeroJ

/-- The pair alike along the reading axis, its two parts equal. -/
def alikePair : Joint2 := (⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩)

end Builder.ThreeSides600
