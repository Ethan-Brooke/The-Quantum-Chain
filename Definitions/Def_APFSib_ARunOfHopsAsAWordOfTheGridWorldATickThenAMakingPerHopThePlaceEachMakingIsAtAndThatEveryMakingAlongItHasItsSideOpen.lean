/-
APF Foundation Ledger — definition node (Sib, 2026-12-14; not gated, not reviewed)
name: APFSib_ARunOfHopsAsAWordOfTheGridWorldATickThenAMakingPerHopThePlaceEachMakingIsAtAndThatEveryMakingAlongItHasItsSideOpen
title: A run of hops as a word of the grid world: a tick then a making per hop, the place each making is at, and
 that every making along it has its side open
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed).
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-14 11:39 Pacific, "do all of these", item 2 of Sib's list of 11:36: M14,
 exit (ii), Sib's share of the Auditor's list (TEE_UP by the builder 07:50): hop branches as executed words, a
 making's success proved, per-heading families prepared and not chosen. The grid world is the builder's
 (Def_APFPaper6_MarksOnTheGrid, supplied); the hop and the run of hops are packet 28's (row 1544).
status: SUPPLIED definitions; no claim.
statement: hopPlace (where a hop on a side takes a place along an axis: ahead on the side with the axis, behind
 on the side against it). hopWord (one hop as a word of the grid world from context g: the tick onto axis g + 1,
 then the making on side s at the place). runWord (a run of hops from context g, given its sides: one hopWord per
 side, the axes following the tick's cycle). runOf (the same run as packet 28's list of axes and sides). AllOpen
 (along the run, each making's side is open in the number carried so far). axesFrom (the axes of n
 ticks from context g). noField (the field that is nought everywhere).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_AHopOfAWaysFieldARunOfHopsItsFieldWhereItReachesWhatItCarriesItsDrawingAndTicksAlongAListOfAxes

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.MarkGrid

namespace APFSib.ExitTwo

/-- 1. Where a hop on side `s` takes a place along axis `k`: ahead on the side with the axis, behind on the side
against it. -/
def hopPlace (k : Fin 3) (s : Bool) (o : V3) : V3 := if s then ahead k o else behind k o

/-- 2. One hop as a word of the grid world from context `g`: the tick onto axis `g + 1`, then the making on side
`s` at the place `p`. -/
def hopWord (g : Fin 3) (p : V3) (s : Bool) : Word Fr g (g + 1) :=
  Word.cons (Fr.tick g) (Word.cons (Fr.mk p (g + 1) s) (Word.nil (g + 1)))

/-- 3. A run of hops from context `g` and place `o`, given its sides: one hop word per side, each making at the
place its hop reaches, the axes following the tick's cycle. -/
def runWord : (g : Fin 3) → V3 → List Bool → WordFrom Fr g
  | g, _, [] => ⟨g, Word.nil g⟩
  | g, o, s :: ss => ⟨(runWord (g + 1) (hopPlace (g + 1) s o) ss).1,
      Word.cons (Fr.tick g) (Word.cons (Fr.mk (hopPlace (g + 1) s o) (g + 1) s)
        (runWord (g + 1) (hopPlace (g + 1) s o) ss).2)⟩

/-- 4. The same run as packet 28's list of axes and sides. -/
def runOf : Fin 3 → List Bool → List (Fin 3 × Bool)
  | _, [] => []
  | g, s :: ss => (g + 1, s) :: runOf (g + 1) ss

/-- 5. The axes of the world's own ticks from context `g`, `n` of them: `g + 1`, `g + 2`, and on. -/
def axesFrom : Fin 3 → ℕ → List (Fin 3)
  | _, 0 => []
  | g, n + 1 => (g + 1) :: axesFrom (g + 1) n

/-- 6. The field that is nought everywhere. -/
def noField : V3 → Num4 := fun _ => ⟨0, 0, 0, 0⟩

/-- 7. Along the run, each making's side is open in the number carried so far. -/
def AllOpen : Fin 3 → Num4 → List Bool → Prop
  | _, _, [] => True
  | g, q, s :: ss => APFPaper6.MarkWorld.SideOpen s (APFPaper6.MarkWorld.relay q) ∧
      AllOpen (g + 1) (APFPaper6.MarkWorld.partOn s (APFPaper6.MarkWorld.relay q)) ss

end APFSib.ExitTwo
