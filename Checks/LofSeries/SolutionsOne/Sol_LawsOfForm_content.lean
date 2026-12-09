import Definitions.Def_LawsOfForm_Arithmetic
import Theorems.Thm_LawsOfForm_form

set_option autoImplicit false

open LawsOfForm

theorem solution (a : Form) : Simplifies (.beside a marked) marked := by
  obtain ⟨u, hu⟩ := LawsOfForm.form a
  apply Simplifies.trans (Simplifies.left marked hu)
  cases u
  · exact .arrangement (.unit _)
  · exact .number

#print axioms solution
