/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOriented_OrientedMultiplicityMarksDrawnSideBySideAddAndAMarkBesideItsReverseLeavesNothingACandidateBasementSentence
title: Oriented multiplicity: marks drawn side by side add, and a mark beside its reverse leaves nothing. A candidate
 basement sentence, typed for a test and not installed
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 22:41 Pacific: "Proceed", to this seat's offer: "type
 oriented multiplicity as a candidate basement sentence in a test world, not installed, and see which of the sum
 and space calls become theorems". The literature's nearest form: Jeffrey M. James, A Calculus of Number Based on
 Spatial Forms (Laws of Form without calling, with an inverse boundary). Not installed; not a ruling.
status: SUPPLIED definitions, for a test. Nothing here is an input.
statement: in words.
 1. (Drawing) Marks drawn side by side: how often each is drawn.
 2. (once) One mark drawn once.
 3. (omult) Oriented multiplicity: at each mark, how often it is drawn less how often its reverse is.
 4. (ReadsOnlyOrientedMultiplicity) The candidate sentence, said of one reading: it reads a drawing only through
    its oriented multiplicity.
 5, 6. (countFirst, countSecond) A count one way at a time by a table, with the drawing in either slot.
 7. (ReadsOnlyWhichAreDrawn) Spencer-Brown's calling, said of one reading: it reads a drawing only through which
    marks are drawn at all.
 8, 9. (hopBack, runDrawing) The hop back along an axis; the drawing of a run of hops.
note: Spencer-Brown's arithmetic reads a mark drawn twice as drawn once (calling) and a crossing crossed again as
 none, so it counts modulo two. The candidate sentence replaces both with counting: like marks add, a mark and its
 reverse cancel. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Count

set_option autoImplicit false

namespace APFOriented

/-- 1. A drawing of marks side by side: how often each mark is drawn (below nought for a formal difference). -/
abbrev Drawing (X : Type*) : Type _ := X → ℤ

variable {X : Type*}

/-- 2. One mark drawn once. -/
def once [DecidableEq X] (x : X) : Drawing X := fun y => if y = x then 1 else 0

/-- 3. The oriented multiplicity of a drawing: at each mark, how often it is drawn less how often its reverse
is. -/
def omult (rev : X → X) (c : Drawing X) : Drawing X := fun x => c x - c (rev x)

/-- 4. The candidate sentence, said of one reading: it reads a drawing only through its oriented
multiplicity. Like marks add, and a mark drawn beside its reverse leaves nothing. -/
def ReadsOnlyOrientedMultiplicity (rev : X → X) {β : Type*} (r : Drawing X → β) : Prop :=
  ∀ c c', omult rev c = omult rev c' → r c = r c'

/-- 5. A count one way at a time by a table, with the drawing in the first slot. -/
def countFirst [Fintype X] (P : X → X → ℤ) (m c : Drawing X) : ℤ := ∑ w, ∑ w', c w * P w w' * m w'

/-- 6. A count one way at a time by a table, with the drawing in the second slot. -/
def countSecond [Fintype X] (P : X → X → ℤ) (m c : Drawing X) : ℤ := ∑ w, ∑ w', m w * P w w' * c w'

/-- 7. Spencer-Brown's calling, said of one reading: it reads a drawing only through which marks are drawn at
all. -/
def ReadsOnlyWhichAreDrawn {β : Type*} (r : Drawing X → β) : Prop :=
  ∀ c c', (∀ x, (c x = 0 ↔ c' x = 0)) → r c = r c'

/-- 8. The reverse of a hop along an axis: the hop back. -/
def hopBack {d : ℕ} (h : Fin d × Bool) : Fin d × Bool := (h.1, !h.2)

/-- 9. The drawing of a run of hops: how often each hop is in it. -/
def runDrawing {d : ℕ} (w : List (Fin d × Bool)) : Drawing (Fin d × Bool) := fun h => (w.count h : ℤ)

end APFOriented
