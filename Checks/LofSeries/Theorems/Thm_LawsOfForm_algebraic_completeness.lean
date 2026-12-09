import Definitions.Def_LawsOfForm_Algebra
import Mathlib.Data.Quot
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.PrimeSeparator



set_option autoImplicit false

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

set_option autoImplicit false
namespace LawsOfForm.Proof

def interp (c : Bool → Bool) (ρ : Nat → Bool) : Expr → Bool
  | .blank => false
  | .var x => ρ x
  | .cross a => c (interp c ρ a)
  | .beside a b => interp c ρ a || interp c ρ b

theorem interp_subst (c : Bool → Bool) (ρ : Nat → Bool) (σ : Nat → Expr) (e : Expr) :
    interp c ρ (subst σ e) = interp c (fun n => interp c ρ (σ n)) e := by
  induction e with
  | blank => rfl
  | var n => rfl
  | cross a ih => simp only [subst, interp, ih]
  | beside a b iha ihb => simp only [subst, interp, iha, ihb]

theorem model_sound (c : Bool → Bool) (p t : Bool)
    (hp : p = true → ∀ a, c (c a || a) = false)
    (ht : t = true → ∀ a b r, c (c (a || r) || c (b || r)) = (c (c a || c b) || r))
    {a b : Expr} (h : AlgebraBy p t a b) : ∀ ρ, interp c ρ a = interp c ρ b := by
  induction h with
  | refl => intro ρ; rfl
  | symm h ih => intro ρ; exact (ih ρ).symm
  | trans h k ih ik => intro ρ; exact (ih ρ).trans (ik ρ)
  | assoc a b d => intro ρ; simp only [interp, Bool.or_assoc]
  | comm a b => intro ρ; simp only [interp, Bool.or_comm]
  | unit a => intro ρ; simp only [interp, Bool.false_or]
  | cross h ih => intro ρ; simp only [interp, ih]
  | left d h ih => intro ρ; simp only [interp, ih]
  | right a h ih => intro ρ; simp only [interp, ih]
  | position_rule h a => intro ρ; exact hp h _
  | transposition_rule h a b r => intro ρ; exact ht h _ _ _
  | replacement σ h ih => intro ρ; simp only [interp_subst]; exact ih _

theorem interp_not (ρ : Nat → Bool) (e : Expr) : interp Bool.not ρ e = eval ρ e := by
  induction e with
  | blank => rfl
  | var n => rfl
  | cross a ih => simp only [interp, eval, ih]
  | beside a b iha ihb => simp only [interp, eval, iha, ihb]

theorem sound {a b : Expr} (h : Algebra a b) : Valid a b := by
  have hp : ∀ a : Bool, (!(!a || a)) = false := by decide
  have ht : ∀ a b r : Bool, (!(!(a || r) || !(b || r))) = (!(!a || !b) || r) := by decide
  intro ρ
  simpa only [interp_not] using model_sound Bool.not true true (fun _ => hp) (fun _ => ht) h ρ

theorem eval_subst (ρ : Nat → Bool) (σ : Nat → Expr) (e : Expr) :
    eval ρ (subst σ e) = eval (fun n => eval ρ (σ n)) e := by
  simpa only [interp_not] using interp_subst Bool.not ρ σ e

end LawsOfForm.Proof

set_option autoImplicit false
namespace LawsOfForm.Proof
open Order
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem ideal_eval (J : Ideal Q) (hJ : J.IsPrime) (e : Expr) :
    eval (fun n => decide (q (.var n) ∉ J)) e = decide (q e ∉ J) := by
  classical
  induction e with
  | blank => simp [eval]
  | var n => rfl
  | cross e ih =>
      simp only [eval, ih, q_cross]
      have hc : (q e)ᶜ ∉ J ↔ q e ∈ J := by
        constructor
        · intro h; exact hJ.mem_or_compl_mem.resolve_right h
        · intro h hn; exact hJ.toIsProper.notMem_of_compl_mem hn h
      by_cases h : q e ∈ J <;> simp [hc, h]
  | beside a b iha ihb =>
      simp only [eval, iha, ihb, q_beside, Ideal.sup_mem_iff]
      by_cases ha : q a ∈ J <;> by_cases hb : q b ∈ J <;> simp [ha, hb]

theorem valid_le {a b : Expr} (h : Valid a b) : q a ≤ q b := by
  classical
  by_contra hn
  have hd : Disjoint (PFilter.principal (q a) : Set Q) (Ideal.principal (q b) : Set Q) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hn (le_trans (PFilter.mem_principal.mp hx) (Ideal.mem_principal.mp hy))
  obtain ⟨J, hJ, hi, hf⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  have hb : q b ∈ J := hi Ideal.mem_principal_self
  have ha : q a ∉ J := fun ha => Set.disjoint_left.mp hf (PFilter.mem_principal.mpr le_rfl) ha
  have he := h (fun n => decide (q (.var n) ∉ J))
  rw [ideal_eval J hJ a, ideal_eval J hJ b] at he
  simp [ha, hb] at he

theorem complete {a b : Expr} (h : Valid a b) : Algebra a b := by
  apply q_eq.mp
  exact le_antisymm (valid_le h) (valid_le (fun ρ => (h ρ).symm))

end LawsOfForm.Proof
open LawsOfForm

theorem LawsOfForm.algebraic_completeness (a b : Expr) :
  Algebra a b ↔ Valid a b := by
  exact ⟨LawsOfForm.Proof.sound, LawsOfForm.Proof.complete⟩


