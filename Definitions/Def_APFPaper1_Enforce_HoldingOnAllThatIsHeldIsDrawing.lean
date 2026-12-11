/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper1_Enforce_HoldingOnAllThatIsHeldIsDrawing
title: The hinge said only of all that is held, and a world where the other side is in reach from some held states only
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's ruling of 2026-11-25, 19:39 Pacific time ("Yes"), as this seat's record
 RULING_the_keeper_puts_a_held_state_back_as_far_as_the_perturbations_can_tell_2026-11-25 has it.
 Def_APFPaper1_Enforce_HoldingIsDrawing of pass 188, for DrawsOne and for the hinge at each held state.
 Def_APFPaper1_Enforce_MaintainsAgainst of pass 184. For the hinge: FOUNDATION_INPUTS at revision
 2026-11-20.2, B02 ("A distinction is a finite, enforceable separator of continuation profiles."), and
 Paper 1 Supplement v9.28, line 1750 ("maintaining the separated alternatives against admissible
 perturbations"). FOUNDATION_INPUTS is not consumed.
standing: one definition, and a world (three definitions). HoldingOnAllThatIsHeldIsDrawing IS A
 HYPOTHESIS WRITTEN AS A DEFINITION. IT IS NOT RULED AND IS IN NO DECLARED FORM. It is this seat's
 wording of what "enforceable" says, taken of all that is held at once. The world is supplied.
statement: one definition, a world, and no claim.
contents: HoldingOnAllThatIsHeldIsDrawing: a protocol that maintains a distinction on the held states
 against the perturbations of the class draws it. PartlyInReach: a state is two parts; the second is the
 side; the one perturbation turns the side over where the first part is marked, and nowhere else; the
 first protocol lets the perturbation stand and the second puts the state back.
-/
import Definitions.Def_APFPaper1_Enforce_HoldingIsDrawing

set_option autoImplicit false
namespace APFPaper1.Enforce

/-- The hinge, said only of all that is held: a protocol that maintains a distinction on the held states
against the perturbations of the class draws it. -/
def HoldingOnAllThatIsHeldIsDrawing {X P D Record : Type*} (pert : Set (X → X)) (held : X → Prop)
    (reads : D → X → Bool) (after : P → (X → X) → X → X) (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop) : Prop :=
  ∀ (p : P) (d : D), MaintainsAgainst pert held (reads d) (after p) →
    DrawsOne maintained sufficient usesToRealize p d

end APFPaper1.Enforce

namespace APFPaper5.K1
namespace PartlyInReach

/-- Two parts. The second is the side. -/
abbrev St : Type := Bool × Bool

/-- One perturbation: it turns the side over where the first part is marked, and nowhere else. -/
def pert : Set (St → St) := {t | t = fun z => (z.1, xor z.2 z.1)}

/-- Two protocols. The first lets the perturbation stand. The second puts the state back. -/
def after (q : Bool) (t : St → St) (z : St) : St := if q then z else t z

end PartlyInReach
end APFPaper5.K1
