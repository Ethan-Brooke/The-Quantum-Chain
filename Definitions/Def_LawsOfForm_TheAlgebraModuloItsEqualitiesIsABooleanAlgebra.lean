/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-06; not gated, not reviewed)
name: LawsOfForm_TheAlgebraModuloItsEqualitiesIsABooleanAlgebra
title: The primary algebra taken modulo its own equalities, and that quotient as a Boolean algebra; with the reading
 of an expression under any choice of crossing (the archive's proof of algebraic completeness, its definitions part)
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The archive's Laws of Form series, its solution to LawsOfForm.algebraic_completeness
 (Sol_algebraic_completeness.lean, sha256 e8413a12638b33ceb141a12494e2fe8cfc35076d25f35acf0475c2680d80e808), sent
 by Sib in MSG 205 (2026-12-06 16:03) from her second-built mirror of the series. Its three bundles are this tree's
 Def_LawsOfForm_Arithmetic, _Algebra and _Canonical, the same bytes. Carried in under call 38 (record 127).
status: COPIED, split for the gate. Lines 11 to 131 of the solution and its definition of interp, unchanged; the
 lemmas the instances need are kept beside them, as Definitions files in this tree may hold.
statement: in words. Algebraic equality is a setoid on expressions; on the quotient, beside is a join and the cross a
 complement; the quotient is a Boolean algebra (Mathlib's BooleanAlgebra). interp c reads an expression with c in
 place of the cross.
note: Nothing here is new mathematics; it is the archive's construction, moved into a definitions file so the
 theorem file of this pass holds no definition. No lane. No claim that the transfer is forced, that the carrier gap
 is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_LawsOfForm_Algebra
import Mathlib.Data.Quot
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.PrimeSeparator

set_option autoImplicit false

namespace LawsOfForm.Proof

def algSetoid : Setoid Expr where
  r := Algebra
  iseqv := ⟨AlgebraBy.refl, AlgebraBy.symm, AlgebraBy.trans⟩

abbrev Q := Quotient algSetoid
def q (e : Expr) : Q := Quotient.mk algSetoid e
def qc : Q → Q := Quotient.map Expr.cross (fun _ _ h => AlgebraBy.cross h)
def qs : Q → Q → Q := Quotient.map₂ Expr.beside (fun _ _ h _ _ k =>
  AlgebraBy.trans (AlgebraBy.left _ h) (AlgebraBy.right _ k))

instance : Zero Q := ⟨q .blank⟩
instance : Add Q := ⟨qs⟩
local prefix:80 "~" => qc

theorem qs_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      induction c using Quotient.inductionOn with | _ c =>
        exact Quotient.sound (AlgebraBy.assoc a b c)

theorem qs_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      exact Quotient.sound (AlgebraBy.comm a b)

@[simp] theorem zero_qs (a : Q) : 0 + a = a := by
  induction a using Quotient.inductionOn with | _ a =>
    exact Quotient.sound (AlgebraBy.unit a)

@[simp] theorem qs_zero (a : Q) : a + 0 = a := by rw [qs_comm, zero_qs]

@[simp] theorem position (a : Q) : ~(~a + a) = 0 := by
  induction a using Quotient.inductionOn with | _ a =>
    exact Quotient.sound (AlgebraBy.position_rule rfl a)

theorem transposition (a b r : Q) : ~(~(a + r) + ~(b + r)) = ~(~a + ~b) + r := by
  induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
      induction r using Quotient.inductionOn with | _ r =>
        exact Quotient.sound (AlgebraBy.transposition_rule rfl a b r)

@[simp] theorem reflection (a : Q) : ~(~a) = a := by
  calc
    ~(~a) = ~(~(~a) + ~a) + ~(~a) := by rw [position, zero_qs]
    _ = ~(~(~a + ~(~a)) + ~(a + ~(~a))) := (transposition (~a) a (~(~a))).symm
    _ = ~(~(a + ~(~a))) := by rw [qs_comm (~a) (~(~a)), position, zero_qs]
    _ = ~(~(~(~a) + a) + ~(~a + a)) := by rw [position, qs_zero, qs_comm (~(~a)) a]
    _ = ~(~(~(~a)) + ~(~a)) + a := transposition (~(~a)) (~a) a
    _ = a := by rw [position, zero_qs]

def qt : Q := ~0
def qi (a b : Q) : Q := ~(~a + ~b)

theorem complement_sum (a : Q) : ~a + a = qt := by
  have h := congrArg qc (position a)
  simpa only [reflection, qt] using h

@[simp] theorem qi_top (a : Q) : qi a qt = a := by simp [qi, qt]

@[simp] theorem qi_compl (a : Q) : qi a (~a) = 0 := by simp [qi]

@[simp] theorem qs_self (a : Q) : a + a = a := by
  have h := transposition a (~a) a
  change qi (a + a) (~a + a) = qi a (~a) + a at h
  simpa only [complement_sum, qi_top, qi_compl, zero_qs] using h

@[simp] theorem qt_qs (a : Q) : qt + a = qt := by
  calc qt + a = (~a + a) + a := by rw [complement_sum]
       _ = ~a + (a + a) := qs_assoc _ _ _
       _ = qt := by rw [qs_self, complement_sum]

@[simp] theorem qi_zero (a : Q) : qi 0 a = 0 := by
  change ~(qt + ~a) = 0
  rw [qt_qs]
  exact reflection 0

theorem qi_comm (a b : Q) : qi a b = qi b a := by simp only [qi, qs_comm]
theorem qi_assoc (a b c : Q) : qi (qi a b) c = qi a (qi b c) := by
  simp only [qi, reflection, qs_assoc]

theorem qi_qs_self (a b : Q) : qi a (a + b) = a := by
  have h := transposition 0 b a
  change qi (0 + a) (b + a) = qi 0 b + a at h
  simpa only [zero_qs, qi_zero, qs_comm b a] using h

theorem qs_qi_self (a b : Q) : a + qi a b = a := by
  have h := congrArg qc (qi_qs_self (~a) (~b))
  simpa only [qi, reflection] using h

theorem qi_distrib (a b c : Q) : qi (a + b) c = qi a c + qi b c := by
  have h := congrArg qc (transposition (~a) (~b) (~c))
  simpa only [qi, reflection] using h.symm

instance : Max Q := ⟨qs⟩
instance : Min Q := ⟨qi⟩
instance : Lattice Q := Lattice.mk' qs_comm qs_assoc qi_comm qi_assoc qs_qi_self qi_qs_self
instance : DistribLattice Q where
  toLattice := inferInstance
  le_sup_inf a b c := le_of_eq (by
    change qi (a + b) (a + c) = a + qi b c
    rw [qs_comm a b, qs_comm a c]
    exact (transposition b c a).trans (qs_comm (qi b c) a))

instance : BooleanAlgebra Q where
  toDistribLattice := inferInstance
  compl := qc
  top := qt
  bot := 0
  inf_compl_le_bot a := le_of_eq (qi_compl a)
  top_le_sup_compl a := le_of_eq (by change qt = a + ~a; rw [qs_comm, complement_sum])
  le_top a := by change a + qt = qt; rw [qs_comm, qt_qs]
  bot_le a := by change 0 + a = a; exact zero_qs a

@[simp] theorem q_blank : q .blank = (⊥ : Q) := rfl
@[simp] theorem q_cross (a : Expr) : q (.cross a) = (q a)ᶜ := rfl
@[simp] theorem q_beside (a b : Expr) : q (.beside a b) = q a ⊔ q b := rfl
theorem q_eq {a b : Expr} : q a = q b ↔ Algebra a b := Quotient.eq

end LawsOfForm.Proof

namespace LawsOfForm.Proof

def interp (c : Bool → Bool) (ρ : Nat → Bool) : Expr → Bool
  | .blank => false
  | .var x => ρ x
  | .cross a => c (interp c ρ a)
  | .beside a b => interp c ρ a || interp c ρ b

end LawsOfForm.Proof
