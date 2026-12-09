/- Scaffolding of this seat (Sib, 2026-12-06). Not an archive file and not a theorem node of any chain.
Mission I's solution files for content and value_complete import a module of this name for the accepted
theorem LawsOfForm.form and for nothing else. On the platform that module holds the accepted theorem. Here it
is proved again so the two solutions can be checked with no placeholder: the statement is the one in the
archive's reference file Theorems/form.lean, and the proof is the archive's own (its file Proofs.lean),
copied under a namespace of this seat so that no other name enters the namespace LawsOfForm. -/
import Definitions.Def_LawsOfForm_Arithmetic

set_option autoImplicit false

namespace APFSibScaffold

open LawsOfForm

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

end APFSibScaffold

namespace LawsOfForm

theorem form (a : Form) : ∃ b : Bool, Simplifies a (normal b) :=
  ⟨value a, APFSibScaffold.normalizes a⟩

end LawsOfForm
