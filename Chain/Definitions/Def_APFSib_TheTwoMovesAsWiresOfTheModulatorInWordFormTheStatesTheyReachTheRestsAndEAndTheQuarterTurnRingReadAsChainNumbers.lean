/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-19; not gated, not reviewed)
name: APFSib_TheTwoMovesAsWiresOfTheModulatorInWordFormTheStatesTheyReachTheRestsAndEAndTheQuarterTurnRingReadAsChainNumbers
title: The two moves as wires of the modulator in word form, the states they reach, the rests and E, and the
 quarter-turn ring read as chain numbers
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-19 09:43: "Yes notify the team then continue to push at any remaining limits".
 The world of marks in word form is the tree's (Def_APFMark_TheWorldOfMarksWithWordsOfWiresAndReadings; the
 modulator, its feed-back and its ring wire in Def_APFMark_WiresAndTheFeedBackInTheWorldOfMarksWithAnythingInside).
 The chain's quarter turn of a number is APFSib.Links.iPow.
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs here.
statement: in words.
 1. The wire of a move: the feed-back for the side turned over; one step of the ring, its input the cell inside
    the mark, for one step.
 2. A move made by its wire.
 3. A list of moves as a word of the world of marks in word form.
 4. The modulator's states reached from states that read as rests, by the two wires; a move among them; three
    readings, through what the state reads as.
 5. The four rests as reached states; E, the state one turn of the side and one step on from the second rest.
 6. The quarter-turn ring read as chain numbers: member j as a fixed number turned its count of quarter turns,
    the links as they are.
 7. The chain's turn of numbers by a count at each member, with the chain's rule on the links.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_E4OnK1sSideAndRingTwoMovesTheStatesReachedFromTheRestsThreeReadingsAndCertificatesOfTheirCausalStates
import Definitions.Def_APFSib_ATurnByAChoiceAtEachMemberOfEitherRingAWordThatMakesItAndTheChainsRuleForLinksAlongAStep
import Definitions.Def_APFMark_TheWorldOfMarksWithWordsOfWiresAndReadings
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false

namespace APFSib.E4Ring

open APFMark.Inside APFPaper1.Continuation

/-- 1. The wire of a move: `false`, the feed-back; `true`, one step of the ring given the cell inside the mark. -/
def moveWire : Bool → Wire modulator.dims
  | false => feedBack modulator 0 0
  | true => ringWireIn cellIn

/-- 2. A move made by its wire. -/
def wireMove (m : Bool) (x : APFMark.Inside.St modulator) : APFMark.Inside.St modulator := runWire modulator.dims (moveWire m) x

/-- 3. A list of moves as a word of the world of marks in word form. -/
def movesRun : List Bool → Word APFMark.Words.Fr modulator modulator
  | [] => Word.nil modulator
  | m :: w => Word.cons (APFMark.Words.Fr.wire modulator (moveWire m)) (movesRun w)

/-- 4. The modulator's states reached from states that read as rests, by the two wires. -/
inductive WReached : APFMark.Inside.St modulator → Prop
  | fromRest (j : Fin 4) {x : APFMark.Inside.St modulator} : readsCell x = rest j → WReached x
  | byMove (m : Bool) {x : APFMark.Inside.St modulator} : WReached x → WReached (wireMove m x)

abbrev WSt : Type := {x : APFMark.Inside.St modulator // WReached x}

def wReachMove (m : Bool) (x : WSt) : WSt := ⟨wireMove m x.1, WReached.byMove m x.2⟩

def wMarks37 (x : WSt) : Bool × Bool := rawMarks37 (readsCell x.1)

def wMark3 (x : WSt) : Bool := rawMark3 (readsCell x.1)

def wMarksAll (x : WSt) : Fin 8 → Bool := rawMarksAll (readsCell x.1)

/-- 5. The four rests as reached states; E, one turn of the side and one step on from the second rest. -/
def restR (j : Fin 4) : RSt := ⟨rest j, Reached.fromRest j⟩

def stateE : RSt := ⟨move true (move false (rest 1)), Reached.byMove true (Reached.byMove false (Reached.fromRest 1))⟩

end APFSib.E4Ring

namespace APFSib.QuarterTurnRing

open APFPaper6.TurnRule3

/-- 6. The quarter-turn ring read as chain numbers: member `j` as `ψ0` turned its count of quarter turns. -/
def asNumbers (ψ0 : Num4) (x : QS) : (Fin 3 → Num4) × (Fin 3 → ZMod 4) :=
  (fun j => APFSib.Links.iPow (x.1 j) ψ0, x.2)

/-- 7. The chain's turn of the numbers by a count at each member, with the chain's rule on the links. -/
def chainTurnBy (g : Fin 3 → ZMod 4) (y : (Fin 3 → Num4) × (Fin 3 → ZMod 4)) :
    (Fin 3 → Num4) × (Fin 3 → ZMod 4) :=
  (fun j => APFSib.Links.iPow (g j) (y.1 j), APFSib.ChainRule.turnLinksAlong (fun k : Fin 3 => k + 1) g y.2)

end APFSib.QuarterTurnRing
