/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-02; not gated, not reviewed)
name: APFSib_OnTheGridTheTwoEndsOfWhatIsHeldBothSidesOpenAWayWhollyAtAPlaceOnASideAStrikeOnTheNextMarkAndAnAnswer
title: On the grid with one way: the level of a place, the far end and the near end of what is held, both sides of
 the present mark open somewhere, a way wholly at a place on a side, a strike on the next mark and an answer to it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-02 12:56 Pacific: "lets figure this out -The grid half does not carry it."
 The builder's grid with one way (Def_APFPaper6_MarksOnTheGrid), which these definitions follow.
status: SUPPLIED definitions, and typing choices of this seat. That what is held on the grid is a way wholly at a
 place on a side, and not a side read at a place nor the reading of a record, is a CHOICE and is not ruled. That the
 perturbations are the makings on the next mark, one place ahead and one place behind, is a CHOICE and is not
 ruled. The theorem file shows that each such step, and the answer, is what a word of the world does.
statement: in words.
 1. (level) The level of a place: the sum of its three numbers. A record of the rule moves the part with the axis
    one level up and the part against it one level down.
 2. (FarEnd, NearEnd, HasEnds) Nothing is held above a level, and at that level some number, laid along the next
    axis, has a part with it. The same below, with a part against it. A field has both ends.
 3. (BothOpen) Both sides of the present mark are open somewhere.
 4. (WhollyAt, isWhollyAt) The way is wholly at a place on a side: that side is open there, the other is shut
    there, and no side is open anywhere else. And the same as a reading.
 5. (afterAStrike, strikeWord, strikes) A record of the rule, a making on the next mark at a place, and two more
    records of the rule: the state left, the word, and the two such steps at a held place, one ahead on the side
    with the axis and one behind on the side against it.
 6. (afterTheAnswer, answerWord) Three records of the rule and the making of the held side at its place.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFPaper6_MarksOnTheGrid

set_option autoImplicit false

namespace APFSib.GridHinge

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6.MarkGrid APFPaper6

/-- The level of a place: the sum of its three numbers. -/
def level (p : V3) : ℤ := p.x + p.y + p.z

/-- Nothing is held above level `M`, and at that level some number, laid along the next axis, has a part with
it. -/
def FarEnd (ψ : V3 → Num4) (M : ℤ) : Prop :=
  (∀ p : V3, M < level p → ψ p = ⟨0, 0, 0, 0⟩) ∧
    ∃ p : V3, level p = M ∧ MarkWorld.SideOpen true (MarkWorld.relay (ψ p))

/-- Nothing is held below level `m`, and at that level some number, laid along the next axis, has a part
against it. -/
def NearEnd (ψ : V3 → Num4) (m : ℤ) : Prop :=
  (∀ p : V3, level p < m → ψ p = ⟨0, 0, 0, 0⟩) ∧
    ∃ p : V3, level p = m ∧ MarkWorld.SideOpen false (MarkWorld.relay (ψ p))

/-- A field has both ends. -/
def HasEnds (ψ : V3 → Num4) : Prop := ∃ M m : ℤ, FarEnd ψ M ∧ NearEnd ψ m

/-- Both sides of the present mark are open somewhere. -/
def BothOpen (ψ : V3 → Num4) : Prop :=
  (∃ p : V3, MarkWorld.SideOpen true (ψ p)) ∧ ∃ p : V3, MarkWorld.SideOpen false (ψ p)

/-- The way is wholly at place `p` on side `s`: that side is open there, the other is shut there, and no side
is open anywhere else. -/
def WhollyAt (p : V3) (s : Bool) (ψ : V3 → Num4) : Prop :=
  MarkWorld.SideOpen s (ψ p) ∧ ¬ MarkWorld.SideOpen (!s) (ψ p) ∧
    ∀ p' : V3, p' ≠ p → ∀ t : Bool, ¬ MarkWorld.SideOpen t (ψ p')

/-- The same, as a reading. -/
noncomputable def isWhollyAt (p : V3) (s : Bool) (x : St) : Bool :=
  @decide (WhollyAt p s x.2) (Classical.propDecidable _)

/-- What a strike leaves: a record of the rule, a making of side `t` of the next mark at place `p'`, and two
more records of the rule. -/
def afterAStrike (g : Fin 3) (p' : V3) (t : Bool) (x : St) : St :=
  act (Fr.tick (g + 1 + 1)) (act (Fr.tick (g + 1)) (made p' (g + 1) t (act (Fr.tick g) x)))

/-- The strike as a word. -/
def strikeWord (g : Fin 3) (p' : V3) (t : Bool) : Word Fr g (g + 1 + 1 + 1) :=
  Word.cons (Fr.tick g) (Word.cons (Fr.mk p' (g + 1) t)
    (Word.cons (Fr.tick (g + 1)) (Word.cons (Fr.tick (g + 1 + 1)) (Word.nil _))))

/-- The two strikes at a held place: one place ahead on the side with the axis, and one place behind on the
side against it. -/
def strikes (g : Fin 3) (p : V3) : Set (St → St) :=
  {afterAStrike g (ahead (g + 1) p) true, afterAStrike g (behind (g + 1) p) false}

/-- What the answer leaves: three records of the rule and the making of the held side at its place. -/
def afterTheAnswer (g : Fin 3) (p : V3) (s : Bool) (y : St) : St :=
  made p (g + 1 + 1 + 1) s (act (Fr.tick (g + 1 + 1)) (act (Fr.tick (g + 1)) (act (Fr.tick g) y)))

/-- The answer as a word. -/
def answerWord (g : Fin 3) (p : V3) (s : Bool) : Word Fr g (g + 1 + 1 + 1) :=
  Word.cons (Fr.tick g) (Word.cons (Fr.tick (g + 1)) (Word.cons (Fr.tick (g + 1 + 1))
    (Word.cons (Fr.mk p (g + 1 + 1 + 1) s) (Word.nil _))))

end APFSib.GridHinge
