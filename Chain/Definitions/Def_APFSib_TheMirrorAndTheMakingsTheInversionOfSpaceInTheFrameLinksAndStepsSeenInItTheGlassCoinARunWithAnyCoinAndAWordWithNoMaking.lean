/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_TheMirrorAndTheMakingsTheInversionOfSpaceInTheFrameLinksAndStepsSeenInItTheGlassCoinARunWithAnyCoinAndAWordWithNoMaking
title: The mirror and the makings: the inversion of space read in the frame, links and the world's steps seen in it,
 the glass coin, a run of the world's steps with any coin for its ticks, and a word with no making
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 15:54 Pacific: "Can't we just derive it?" and 15:58: "The mirror is the same
 world", on the hand of B32 (row 1587): derive it rather than rule it.
status: SUPPLIED definitions; no claim.
statement: in words.
 1. invert p: every axis turned back, the inversion of space.
 2. mirrorF psi: the field read at the inverted place, in the frame of Part 1 (the parts exchanged, the part with the
    axis first turned by the unit). The world seen in the mirror.
 3. mirrorL L: the link on the inverted edge, read the other way along it. The links seen in the mirror.
 4. glassCoin: the relay read in the frame, the coin the mirror shows.
 5. mirrorStep: a step of the world seen in the mirror. A tick stays a tick along its axis; a making at q on a side
    is a making at the inverted place on the other side; the common knock stays; the occupant's knock at q is its
    knock at the inverted place.
 6. runWith c L l psi: the world's steps of l done in turn through links L, the first first, each tick with the coin
    c (row 492's runW is the run with the relay).
 7. MakingFree l: no step of the word l is a making.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheHandAndTheArrowATickWithAnyCoinARunOfThemAHalfTurnOfSpaceLinksReadThroughItAndPremisePWithEitherHand
import Definitions.Def_APFOne_AWaysCarryingThroughAnyLinksTheWorldsOwnStepsTickMakingCommonKnockAndTheOccupantsKnockTheirRunAndTheNumberHeldAloneRunAndReadThere

set_option autoImplicit false

namespace APFSib.Undoing

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links APFOne.AWaysCarrying

/-- 1. Every axis turned back. -/
def invert (p : V3) : V3 := ⟨-p.x, -p.y, -p.z⟩

/-- 2. The world seen in the mirror: the field read at the inverted place, in the frame. -/
def mirrorF (ψ : V3 → Num4) : V3 → Num4 := fun p => frame (ψ (invert p))

/-- 3. The links seen in the mirror: the link on the inverted edge, read the other way along it. -/
def mirrorL (L : Fin 3 → V3 → ZMod 4) : Fin 3 → V3 → ZMod 4 := fun k p => -(L k (behind k (invert p)))

/-- 4. The glass coin: the relay read in the frame. -/
def glassCoin (q : Num4) : Num4 := ⟨q.x + q.z, -q.r - q.y, q.y - q.r, q.z - q.x⟩

/-- 5. A step of the world seen in the mirror. -/
def mirrorStep : WorldStep → WorldStep
  | .tick k => .tick k
  | .make q s => .make (invert q) (!s)
  | .knock => .knock
  | .knockAt q => .knockAt (invert q)

/-- 6. A run of the world's steps through links `L`, the first first, each tick with the coin `c`. -/
def runWith (c : Num4 → Num4) (L : Fin 3 → V3 → ZMod 4) : List WorldStep → (V3 → Num4) → V3 → Num4
  | [], ψ => ψ
  | .tick k :: l, ψ => runWith c L l (tickCoin c k (L k) ψ)
  | .make q s :: l, ψ => runWith c L l (makeW q s ψ)
  | .knock :: l, ψ => runWith c L l (fun p => iTurn (ψ p))
  | .knockAt q :: l, ψ => runWith c L l (knockAtW q ψ)

/-- 7. A word of the world with no making. -/
def MakingFree (l : List WorldStep) : Prop :=
  ∀ st ∈ l, ∀ (q : V3) (s : Bool), st ≠ WorldStep.make q s

end APFSib.Undoing
