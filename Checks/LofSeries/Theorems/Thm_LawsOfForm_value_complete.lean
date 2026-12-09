import Definitions.Def_LawsOfForm_Arithmetic

set_option autoImplicit false

namespace LawsOfForm

theorem value_arrangement {a b : Form} (h : ArrangementEq a b) : value a = value b := by
  induction h <;> simp_all [value, Bool.or_assoc, Bool.or_comm]

theorem value_simplification {a b : Form} (h : Simplifies a b) : value a = value b := by
  induction h with
  | arrangement h => exact value_arrangement h
  | _ => simp_all [value, marked]

theorem value_calculation {a b : Form} (h : Calculates a b) : value a = value b := by
  induction h with
  | simplify h => exact value_simplification h
  | _ => simp_all

theorem value_normal (b : Bool) : value (normal b) = b := by
  cases b <;> rfl

theorem normalizes (a : Form) : Simplifies a (normal (value a)) := by
  induction a with
  | blank => exact .refl _
  | cross a ih =>
    apply Simplifies.trans (Simplifies.cross ih)
    change Simplifies (.cross (normal (value a))) (normal (!(value a)))
    cases h : value a
    · exact .refl _
    · exact .order
  | beside a b iha ihb =>
    apply Simplifies.trans (Simplifies.left b iha)
    apply Simplifies.trans (Simplifies.right (normal (value a)) ihb)
    change Simplifies (.beside (normal (value a)) (normal (value b))) (normal (value a || value b))
    cases ha : value a <;> cases hb : value b
    · exact .arrangement (.unit _)
    · exact .arrangement (.unit _)
    · exact .arrangement (.trans (.comm _ _) (.unit _))
    · exact .number

theorem form (a : Form) : ∃ b : Bool, Simplifies a (normal b) := by
  exact ⟨value a, normalizes a⟩

theorem content (a : Form) : Simplifies (.beside a marked) marked := by
  apply Simplifies.trans (Simplifies.left marked (normalizes a))
  cases h : value a
  · exact .arrangement (.unit _)
  · exact .number

theorem agreement (a : Form) (u v : Bool)
    (hu : Simplifies a (normal u)) (hv : Simplifies a (normal v)) : u = v := by
  have hu' := value_simplification hu
  have hv' := value_simplification hv
  rw [value_normal] at hu' hv'
  exact hu'.symm.trans hv'

theorem distinction (a b : Form)
    (ha : Calculates .blank a) (hb : Calculates marked b) : value a ≠ value b := by
  have ha' := value_calculation ha
  have hb' := value_calculation hb
  simp only [value, marked, Bool.not_false] at ha' hb'
  rw [← ha', ← hb']
  decide

theorem value_complete (a b : Form) : Calculates a b ↔ value a = value b := by
  constructor
  · exact value_calculation
  · intro h
    have ha : Calculates a (normal (value a)) := .simplify (normalizes a)
    have hb : Calculates b (normal (value a)) := by
      rw [h]
      exact .simplify (normalizes b)
    exact .trans ha (.symm hb)

example : Calculates .blank .blank := .simplify (.refl _)
example : Calculates marked marked := .simplify (.refl _)
example : ¬ Calculates .blank marked := by
  intro h
  have hv := value_calculation h
  simp [value, marked] at hv

#print axioms form
#print axioms content
#print axioms agreement
#print axioms distinction
#print axioms value_complete

end LawsOfForm
