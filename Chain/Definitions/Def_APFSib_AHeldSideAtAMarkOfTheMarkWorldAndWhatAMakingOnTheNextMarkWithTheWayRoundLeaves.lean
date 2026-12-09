/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_AHeldSideAtAMarkOfTheMarkWorldAndWhatAMakingOnTheNextMarkWithTheWayRoundLeaves
title: A held side at a mark of the mark world, and what a making on the next mark with the way round leaves
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-02 11:58 Pacific: "proceed", on this seat's line before it: "The hinge
 against a making on another mark, in the mark world." The mark world of Paper 6 and the builder's kind of what
 is held at a mark (shutOn), which these definitions follow.
status: SUPPLIED definitions, and typing choices of this seat. That the perturbations of a held side are the
 makings on the next mark is a CHOICE and is not ruled. That the distinction maintained is the held side, and not
 the reading of its record, is a CHOICE and is not ruled. The theorem file that uses these shows that each such
 step is what a word of the world does.
statement: in words.
 1. (afterAMakingOnTheNextMark) What is left of a state by the turn to the next axis, a making of a side of its
    mark, and two more turns: that making's record drawn, and the number relayed, put on that side, and relayed
    twice.
 2. (makingsOnTheNextMark) The two such steps at a mark, one for each side of the next mark.
 3. (whollyOn) What is held is wholly on a side: that side is open and the other is shut.
 4. (otherShut) The reading: whether the other side is shut.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_KindOfWhatIsHeldAtAMark

set_option autoImplicit false

namespace APFSib.MakingHinge

open APFPaper6.TurnRule3 APFPaper6.MarkWorld

/-- What a making of side `t` on the next mark, with the way round, leaves of a state. -/
def afterAMakingOnTheNextMark (g : Fin 3) (t : Bool) (x : St) : St :=
  (Function.update x.1 (g + 1, t) true, relay (relay (partOn t (relay x.2))))

/-- The two such steps at a mark. -/
def makingsOnTheNextMark (g : Fin 3) : Set (St → St) :=
  {f | ∃ t : Bool, f = afterAMakingOnTheNextMark g t}

/-- What is held is wholly on side `s`: that side is open and the other is shut. -/
def whollyOn (s : Bool) (x : St) : Prop := SideOpen s x.2 ∧ shutOn (!s) x.2 = true

/-- The reading: whether the other side from `s` is shut. -/
def otherShut (s : Bool) (x : St) : Bool := shutOn (!s) x.2

end APFSib.MakingHinge
