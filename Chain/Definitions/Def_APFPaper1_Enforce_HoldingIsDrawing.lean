/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper1_Enforce_HoldingIsDrawing
title: Drawing one distinction in the words of the source data, holding a distinction at a state, the hinge between the two, and source data for the witness world of pass 184
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 18:15 Pacific time ("This is awesome. Let’s derive it to the
 greatest extent possible and prepare to bolt to spine"). Def_APFPaper1_OneRecordEach and
 Def_APFPaper5_K1_SourcePartyScore, on file in this tree, whose clause for one distinction DrawsOne
 names. Def_APFPaper1_Enforce_MaintainsAgainst of pass 184. For the hinge: FOUNDATION_INPUTS at revision
 2026-11-20.2, B02 ("A distinction is a finite, enforceable separator of continuation profiles."), and
 Paper 1 Supplement v9.28, line 1750 ("maintaining the separated alternatives against admissible
 perturbations"). FOUNDATION_INPUTS is not consumed. The files imported are headed at this revision or at
 earlier revisions of the inputs.
standing: three definitions, and source data for a world (three definitions). DrawsOne and HoldsAt are
 names for clauses. HoldingIsDrawing IS A HYPOTHESIS WRITTEN AS A DEFINITION. IT IS NOT RULED AND IS IN NO
 DECLARED FORM. It is this seat's wording of what "enforceable" says, taken at each held state.
statement: three definitions, source data for a world, and no claim.
contents: DrawsOne: a protocol draws a distinction when some records it maintains are sufficient for it
 and are used to realize it; this is the clause of OneRecordEach and of SourceServes for one
 distinction. HoldsAt: a protocol holds a distinction at a state against a class of perturbations when
 its answer to each leaves the state on the side it was on. HoldingIsDrawing: a protocol that holds a
 distinction at a held state draws it. SourceWitness: one distinction, one record, two protocols; the
 second maintains the record and has records sufficient for the distinction, the first maintains none.
-/
import Definitions.Def_APFPaper1_Enforce_MaintainsAgainst
import Definitions.Def_APFPaper1_OneRecordEach

set_option autoImplicit false
namespace APFPaper1.Enforce

/-- A protocol draws one distinction, in the words of the source data: some records it maintains are
sufficient for the distinction and are used to realize it. This is the clause that
`APFPaper1.Source.OneRecordEach` and `APFPaper1.Source.SourceServes` state for each distinction. -/
def DrawsOne {D P Record : Type*} (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (p : P) (d : D) : Prop :=
  ∃ sigma : Set Record, sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma

/-- A protocol holds a distinction at a state against a class of perturbations: after each perturbation
of the class, its answer leaves the state on the side it was on. -/
def HoldsAt {X P D : Type*} (pert : Set (X → X)) (reads : D → X → Bool)
    (after : P → (X → X) → X → X) (p : P) (d : D) (x : X) : Prop :=
  ∀ t ∈ pert, reads d (after p t x) = reads d x

/-- The hinge: to hold a distinction at a held state against the perturbations of the class is to draw
it. -/
def HoldingIsDrawing {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop)
    (reads : D → X → Bool) (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop) : Prop :=
  ∀ (p : P) (d : D) (x : X), held x → HoldsAt pert reads after p d x →
    DrawsOne maintained sufficient usesToRealize p d

/- Source data for the witness world of pass 184: one distinction, one record, two protocols. The
second protocol maintains the record and draws the distinction; the first maintains nothing. -/
namespace SourceWitness

/-- The second protocol maintains the one record; the first maintains none. -/
def maintained (q : Bool) : Set Unit := {_u | q = true}

/-- Only the second protocol has records sufficient for the distinction. -/
def sufficient (q : Bool) (_sigma : Set Unit) (_d : Unit) : Prop := q = true

/-- No condition on which records are used. -/
def usesToRealize (_q : Bool) (_d : Unit) (_sigma : Set Unit) : Prop := True

end SourceWitness

end APFPaper1.Enforce
