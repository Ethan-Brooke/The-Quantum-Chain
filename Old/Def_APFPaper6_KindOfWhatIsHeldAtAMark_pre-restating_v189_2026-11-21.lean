/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_KindOfWhatIsHeldAtAMark
title: The kind of what is held at a place with three marks: for each mark, counted from the present one, and each side, whether that side is shut; and the words that test it
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. As listed in Def_APFPaper6_MarkAndMaking. The pull-back seat's typed forms of
 2026-11-18, read on the build machine in its unbundled files and not imported: FinitelyManyHeld (pass
 129), NoFreeWordErases (pass 127), HeldApart and AMakingErasesAHeldDifference (pass 125). The author's
 ruling of 2026-11-18 15:17 HST (a context has finitely many held states and a continuum comes only
 through finer contexts), as that seat recorded it.
status: SUPPLIED. Names for use in Thm_APFPaper6_what_is_held_at_a_mark_is_the_records_and_the_kind.
statement: shutOn says the part on a heading is nought. turned is the number after no turn, one turn or
 two turns to the next axis. kindOf is the six answers: for each of the three marks, counted from the
 present one, and each side, whether that side is shut. gainAfterOne, gainAfterTwo, readAfterOne and
 readAfterTwo are the words that turn once or twice to the next axis and then gain a side or read a
 record there.
-/
import Definitions.Def_APFPaper6_MarkAndMaking
import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.MarkWorld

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

end APFPaper6.MarkWorld
