/-
name: APFSib_TheSolidOfTheRingOfEightItsCornersEdgesFacesMirrorsAndTheRingTurnedAbout
title: The solid of the ring of eight: its corners, edges, faces and mirrors, and the ring turned about
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, Closet sib/Research, 21 December 2026, 21:28 Pacific (MSG Sib 655); research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. reads, takesKnock, joined: E4's wiring, and when two marks are joined.
 2. endAt, IsCorner, IsEdge, corner: the tetrahedron with two corners cut off, and which mark is which corner.
 3. faces and what is read of them; half, mirrorA, mirrorB; KeepsTheSolid, KeepsTheWiring.
 4. rest, input, sign, number: the four rests and the number read on them. readBy, backStep: the ring turned about.
 5. drawn, sideOf, off: a drawing in whole numbers. readsSix, takesKnockSix: the ring of six.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace APFSib.Solid

open LawsOfForm

/-- The marks that each mark reads. -/
def reads : Fin 8 → List (Fin 8) := ![[7], [0, 2], [0, 3], [2, 4], [6], [4, 3], [1, 7], [6, 5]]

/-- The marks that read the knock. -/
def takesKnock : Fin 8 → Bool := ![true, false, false, false, true, false, false, false]

/-- Two marks are joined when one reads the other. -/
def joined (i j : Fin 8) : Bool := decide (j ∈ reads i) || decide (i ∈ reads j)

/-- A tetrahedron has corners 0, 1, 2, 3. Cut off corners 0 and 1. The end at `x` of the edge from `x` to `y` is then
the new corner `(x, y)` if `x` was cut, and the old corner `(x, x)` if not. -/
def endAt (x y : Fin 4) : Fin 4 × Fin 4 := if x.val < 2 then (x, y) else (x, x)

/-- The corners of the solid. -/
def IsCorner (v : Fin 4 × Fin 4) : Prop := ∃ x y : Fin 4, x ≠ y ∧ v = endAt x y

/-- The edges of the solid: what is left of the six old edges, and the sides of the two cuts. -/
def IsEdge (v w : Fin 4 × Fin 4) : Prop :=
  (∃ x y : Fin 4, x ≠ y ∧ v = endAt x y ∧ w = endAt y x) ∨
  (∃ x y z : Fin 4, x.val < 2 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ v = (x, y) ∧ w = (x, z))

instance (v : Fin 4 × Fin 4) : Decidable (IsCorner v) := by unfold IsCorner; infer_instance

instance (v w : Fin 4 × Fin 4) : Decidable (IsEdge v w) := by unfold IsEdge; infer_instance

/-- Where each mark sits. -/
def corner : Fin 8 → Fin 4 × Fin 4 := ![(0, 3), (0, 2), (0, 1), (1, 0), (1, 2), (1, 3), (2, 2), (3, 3)]

/-- One step outward from a set of marks, keeping off the two marks `a` and `b`. -/
def spread (a b : Fin 8) (S : Finset (Fin 8)) : Finset (Fin 8) :=
  Finset.univ.filter fun j => j ≠ a ∧ j ≠ b ∧ (j ∈ S ∨ ∃ i ∈ S, joined i j)

/-- The six faces, each as its marks in order round it. -/
def faces : List (List (Fin 8)) :=
  [[0, 1, 2], [3, 4, 5], [0, 1, 6, 7], [4, 5, 7, 6], [0, 2, 3, 5, 7], [1, 2, 3, 4, 6]]

/-- The sides of a face. -/
def sides (f : List (Fin 8)) : List (Fin 8 × Fin 8) := f.zip (f.rotate 1)

/-- `i` and `j` are the two ends of a side of `f`. -/
def onFace (i j : Fin 8) (f : List (Fin 8)) : Bool := decide ((i, j) ∈ sides f) || decide ((j, i) ∈ sides f)

/-- A face is a loop of re-entry when it can be walked round with each mark reading the last, one way or the other. -/
def isLoop (f : List (Fin 8)) : Bool :=
  (sides f).all (fun p => decide (p.1 ∈ reads p.2)) || (sides f).all (fun p => decide (p.2 ∈ reads p.1))

/-- The half turn (`halfTurnRenaming`, 12 December). -/
def half : Fin 8 → Fin 8 := ![4, 5, 3, 2, 0, 1, 7, 6]

/-- The mirror that keeps 2 and 3 and changes 6 and 7 over. -/
def mirrorA : Fin 8 → Fin 8 := ![1, 0, 2, 3, 5, 4, 7, 6]

/-- The mirror that keeps 6 and 7 and changes 2 and 3 over. -/
def mirrorB : Fin 8 → Fin 8 := ![5, 4, 3, 2, 1, 0, 6, 7]

/-- A renaming that keeps every join. -/
def KeepsTheSolid (p : Fin 8 → Fin 8) : Prop :=
  Function.Injective p ∧ ∀ i j, joined (p i) (p j) = joined i j

/-- A renaming that keeps the wiring: who reads whom. -/
def KeepsTheWiring (p : Fin 8 → Fin 8) : Prop :=
  Function.Injective p ∧ ∀ i j, p j ∈ reads (p i) ↔ j ∈ reads i

/-- Build up a renaming one mark at a time: `x` may stand for `i` if it agrees with every choice so far. -/
def fits {n : Nat} (J : Fin n → Fin n → Bool) (l : List (Fin n × Fin n)) (i x : Fin n) : Bool :=
  l.all fun q => (J x q.2 == J i q.1) && (J q.2 x == J q.1 i) && (x != q.2)

/-- Every way of building it up over a list of marks. -/
def grow {n : Nat} (J : Fin n → Fin n → Bool) : List (Fin n) → List (List (Fin n × Fin n))
  | [] => [[]]
  | i :: is => (grow J is).flatMap fun l =>
      ((List.finRange n).filter fun x => fits J l i x).map fun x => (i, x) :: l

/-- The four rests, by the marks drawn. -/
def rest : Fin 4 → Fin 8 → Bool :=
  ![![false, false, true, false, false, true, true, false], ![true, false, false, true, false, false, true, false],
    ![false, true, false, true, false, false, false, true], ![false, false, true, false, true, false, false, true]]

/-- The knock's mark at each rest: drawn, not drawn, drawn, not drawn. -/
def input : Fin 4 → Bool := ![true, false, true, false]

/-- A mark read as a sign against its opposite. -/
def sign (x y : Bool) : ℤ := (x.toNat : ℤ) - (y.toNat : ℤ)

/-- The number that the two outputs read. -/
def number (s : Fin 8 → Bool) : GaussianInt := ⟨sign (s 2) (s 3), sign (s 6) (s 7)⟩

/-- The marks that read each mark. -/
def readBy (i : Fin 8) : List (Fin 8) := (List.finRange 8).filter fun j => decide (i ∈ reads j)

/-- The ring with every arrow turned about, and the knock read at 1 and 5. -/
def backStep (a : Bool) (s : Fin 8 → Bool) : Fin 8 → Bool := fun i =>
  !((decide (i = 1 ∨ i = 5) && a) || (readBy i).any s)

/-- One even drawing: the eight marks as points of space. -/
def drawn : Fin 8 → ℤ × ℤ × ℤ :=
  ![(2, -1, 1), (2, 1, 1), (1, 0, 3), (-1, 0, 3), (-2, 1, 1), (-2, -1, 1), (0, 3, -3), (0, -3, -3)]

/-- Which side of the plane through `p`, `q`, `r` the point `s` lies on; nought if it lies in it. -/
def sideOf (p q r s : ℤ × ℤ × ℤ) : ℤ :=
  let u := q - p; let v := r - p; let w := s - p
  u.1 * (v.2.1 * w.2.2 - v.2.2 * w.2.1) - u.2.1 * (v.1 * w.2.2 - v.2.2 * w.1) + u.2.2 * (v.1 * w.2.1 - v.2.1 * w.1)

/-- The side of the plane of face `f` that mark `i` lies on, in that drawing. -/
def off (f : List (Fin 8)) (i : Fin 8) : ℤ :=
  sideOf (drawn (f.getD 0 0)) (drawn (f.getD 1 0)) (drawn (f.getD 2 0)) (drawn i)

/-- The wiring of the ring of six (`LawsOfForm.sixStep`). -/
def readsSix : Fin 6 → List (Fin 6) := ![[1, 2, 3], [0, 2], [1, 3], [1, 2, 5], [1, 3, 5], [2, 3, 4]]

def takesKnockSix : Fin 6 → Bool := ![false, true, true, false, false, false]

end APFSib.Solid
