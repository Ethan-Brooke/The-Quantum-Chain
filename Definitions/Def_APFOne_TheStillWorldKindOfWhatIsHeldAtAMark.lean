/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFOne_TheStillWorldKindOfWhatIsHeldAtAMark
title: The kind of what is held at a mark, as in the mark world, on the still world's data
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 14:55 Pacific: "File this as the close-out plan and start"; the plan
 (Amendment F, item 1), the from-the-inputs check as put to him at 11:57 and in this seat's advice on the point of
 order: re-run the world where nothing moves against inputs revision 2026-11-20.2. FOUNDATION_INPUTS at
 2026-11-20.2 (sha256 05c831bf...), its six commitments. The mark world of Paper 6 and its files of passes 95 to 99,
 from which this file is made.
status: SUPPLIED definitions: the mark world with every fragment leaving the state as it was. Nothing is derived from
 the inputs.
statement: in words.
 1. Every definition of Def_APFPaper6_KindOfWhatIsHeldAtAMark, word for word, in namespace APFOne.StillWorld.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_TheStillWorldTheMarkWorldWithEveryFragmentLeavingTheStateAsItWas
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne.StillWorld

/-- Whether a side is shut: the part on its heading is nought. -/
def shutOn : Bool → Num4 → Bool
  | true, q => decide (q.r = 0 ∧ q.x = 0)
  | false, q => decide (q.y = 0 ∧ q.z = 0)

/-- The number after no turn, one turn or two turns to the next axis. -/
def turned (j : Fin 3) (q : Num4) : Num4 := ![q, relay q, relay (relay q)] j

/-- The kind of what is held: for each of the three marks, counted from the present one, and each side,
whether that side is shut. -/
def kindOf (q : Num4) : Fin 3 × Bool → Bool := fun i => shutOn i.2 (turned i.1 q)

/-- Turn to the next axis and gain a side of its mark. -/
def gainAfterOne (g : Fin 3) (s : Bool) : WordFrom Fr g :=
  ⟨g + 1, Word.cons (Fr.cross g) (Word.single (Fr.mk (g + 1) s))⟩

/-- Turn twice and gain a side of the mark reached. -/
def gainAfterTwo (g : Fin 3) (s : Bool) : WordFrom Fr g :=
  ⟨g + 1 + 1, Word.cons (Fr.cross g) (Word.cons (Fr.cross (g + 1)) (Word.single (Fr.mk (g + 1 + 1) s)))⟩

/-- Turn to the next axis and read a record of its mark. -/
def readAfterOne (g : Fin 3) (s : Bool) : WordFrom Fr g :=
  ⟨g + 1, Word.cons (Fr.cross g) (Word.single (Fr.rd (g + 1) s))⟩

/-- Turn twice and read a record of the mark reached. -/
def readAfterTwo (g : Fin 3) (s : Bool) : WordFrom Fr g :=
  ⟨g + 1 + 1, Word.cons (Fr.cross g) (Word.cons (Fr.cross (g + 1)) (Word.single (Fr.rd (g + 1 + 1) s)))⟩

end APFOne.StillWorld
