/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-27; not gated, not reviewed)
name: APFSib_TheJointAtAPlaceAsFourComplexNumbersAndTheMatricesOfWhatActsOnIt
title: K2 at one place. The joint of two ways at a place read as four complex numbers, one at each corner; the matrices of what acts on it in the world of two ways at a place (each way's two makings and each way's turn onto its next axis) and in the one world at a place (the makings, the tie's two makings and the common quarter turn); the matrix of a word; the weight form on the four numbers; and the state a held joint gives
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 09:08 Pacific: "yes, proeed as advised", of call 34, whose advice took this seat's
 stated next steps: the match of the builder's passes 235 to 239, then K2's clauses 4, 6, 10 and 12 at one place
 (RULING_call_34_as_advised_…_2026-11-27). The note from Sib of 08:20, what remains for K2, section 4. The world of
 two ways at a place, Def_APFPaper6_TwoWaysWorld, whose fragments are a reading, a making and each way's turn
 onto its next axis. Paper 5 Supplement v7.33, the theorem at lines 2742 to 2794 (S2 and S6).
status: SUPPLIED definitions. Nothing is derived from the inputs. The reading of a joint as four complex numbers
 is a change of coordinates, not a claim about what a joint is.
statement: in words.
 1. Ix: the four corners of a joint, the first way's side and then the second way's, index 0 being the side
    with the axis. cpart, toC: a way's number as its two parts, each a complex number (the part with the axis
    and the part against it), and a joint as its four complex numbers.
 2. ix: a side's index. relayM: a way's turn onto its next axis on its two parts, the matrix with rows (1, i)
    and (1, -i). sideM s: the matrix that keeps the part on side s.
 3. firstM, secondM: a matrix of one way acting on the joint, the other way left as it was.
 4. makingM w s: the making of side s by way w. pairM u: the tie's making (true: both on the same side;
    false: on opposite sides). quarterM: the common quarter turn, i times the identity.
 5. fragM, wordM: the matrix of a fragment, and of a word, of the world of two ways at a place.
 6. fragmentsAtAPlace: the matrices of its fragments. oneWorldAtAPlace: the matrices of what acts at one place
    of the one world: each way's makings, the tie's makings and the common quarter turn.
 7. wform u v: the real part of the sum over the corners of the conjugate of u times v; on a joint read as
    four complex numbers it is the sum of the products of the eight whole-number parts (the weight form).
 8. stateAt ψ M: the weight form of ψ with M applied to ψ, over the weight of ψ.
 9. IsEffectM e: for every u, the weight form of u with e applied to u is at least nought and at most the
    weight of u.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here says the weight, or any score, is a probability.
-/
import Definitions.Def_APFPaper6_TwoWaysWorld
import Definitions.Def_APFPaper6_TheMarkOfThePair
import Definitions.Def_APFSib_TheRecordOfAPairReadTogether
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.Complex.Module

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.TwoWays Matrix Complex

namespace APFSib.Place

/-- 1. The four corners of a joint: the first way's side, then the second way's; index 0 is the side with
the axis. -/
abbrev Ix : Type := Fin 2 × Fin 2

/-- 1. A way's number as its two parts, each a complex number. -/
def cpart (q : Num4) : Fin 2 → ℂ := ![⟨q.r, q.x⟩, ⟨q.y, q.z⟩]

/-- 1. A joint as its four complex numbers. -/
def toC (J : Joint2) : Ix → ℂ := fun i => (![cpart J.1, cpart J.2] i.1) i.2

/-- 2. A side's index. -/
def ix : Bool → Fin 2
  | true => 0
  | false => 1

/-- 2. A way's turn onto its next axis, on its two parts. -/
def relayM : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, I], ![1, -I]]

/-- 2. The matrix that keeps the part on side `s`. -/
def sideM (s : Bool) : Matrix (Fin 2) (Fin 2) ℂ := single (ix s) (ix s) 1

/-- 3. A matrix of the first way acting on the joint, the second way left as it was. -/
def firstM (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Ix Ix ℂ :=
  Matrix.of fun i j => A i.1 j.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i.2 j.2

/-- 3. A matrix of the second way acting on the joint, the first way left as it was. -/
def secondM (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix Ix Ix ℂ :=
  Matrix.of fun i j => (1 : Matrix (Fin 2) (Fin 2) ℂ) i.1 j.1 * A i.2 j.2

/-- 4. The making of side `s` by way `w` (true: the first way). -/
def makingM : Bool → Bool → Matrix Ix Ix ℂ
  | true, s => firstM (sideM s)
  | false, s => secondM (sideM s)

/-- 4. The tie's making: with `true`, both ways on the same side; with `false`, on opposite sides. -/
def pairM : Bool → Matrix Ix Ix ℂ
  | true => makingM true true * makingM false true + makingM true false * makingM false false
  | false => makingM true true * makingM false false + makingM true false * makingM false true

/-- 4. The common quarter turn. -/
def quarterM : Matrix Ix Ix ℂ := I • (1 : Matrix Ix Ix ℂ)

/-- 5. The matrix of a fragment of the world of two ways at a place. -/
def fragM : {g h : Ctx} → Fr g h → Matrix Ix Ix ℂ
  | _, _, .rd _ _ _ => 1
  | _, _, .mk _ w s => makingM w s
  | _, _, .turn1 _ => firstM relayM
  | _, _, .turn2 _ => secondM relayM

/-- 5. The matrix of a word: the first fragment acts first. -/
def wordM : {g h : Ctx} → APFPaper1.Continuation.Word Fr g h → Matrix Ix Ix ℂ
  | _, _, .nil _ => 1
  | _, _, .cons f ws => wordM ws * fragM f

/-- 6. The matrices of the fragments of the world of two ways at a place. -/
def fragmentsAtAPlace : Set (Matrix Ix Ix ℂ) := {M | ∃ (g h : Ctx) (f : Fr g h), fragM f = M}

/-- 6. The matrices of what acts at one place of the one world. -/
def oneWorldAtAPlace : Set (Matrix Ix Ix ℂ) :=
  {M | (∃ w s, M = makingM w s) ∨ (∃ u, M = pairM u) ∨ M = quarterM}

/-- 7. The weight form on four complex numbers. -/
def wform (u v : Ix → ℂ) : ℝ := (star u ⬝ᵥ v).re

/-- 8. The state a held `ψ` gives a matrix. -/
noncomputable def stateAt (ψ : Ix → ℂ) (M : Matrix Ix Ix ℂ) : ℝ := wform ψ (M *ᵥ ψ) / wform ψ ψ

/-- 9. An effect: between nought and the identity in the weight form. -/
def IsEffectM (e : Matrix Ix Ix ℂ) : Prop :=
  ∀ u : Ix → ℂ, 0 ≤ wform u (e *ᵥ u) ∧ wform u (e *ᵥ u) ≤ wform u u

end APFSib.Place
