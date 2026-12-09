/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee
title: A change of state that the perturbations of a class cannot see, a protocol that puts a held state back up to such a change, and the world of one side with the ring of eight marks
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 19:11 Pacific time ("Tee this up after a review of gauge and
 quantum"), given on this seat's question whether the keeper puts back everything or only the side.
 Def_APFPaper1_Enforce_MaintainsAgainst of pass 184. Def_LawsOfForm_Modulator, the archive's file,
 carried unchanged at pass 186, for settle and eightStep. FOUNDATION_INPUTS is not consumed.
standing: two definitions, and a world (seven definitions). UnseenByPerturbations and PutsBackUpToUnseen
 ARE THIS SEAT'S WORDING. THEY ARE NOT RULED AND ARE IN NO DECLARED FORM. PutsBackUpToUnseen is a
 hypothesis written as a definition. The world is supplied; it is not a world of the inputs.
statement: two definitions, a world, and no claim.
contents: UnseenByPerturbations: a change of state leaves the side as it reads, takes held states to held
 states, and each perturbation of the class does the same after it as before it. "Cannot see" is said of
 that one side and that one class only. It is not said of every later record, so it is not the gauge
 case of Paper 2. PutsBackUpToUnseen: what the protocol leaves after a perturbation of a held state is
 that state changed by something of that kind. SideAndRing: a state is a side with a ring of eight
 marks whose input is the side. The state is held when the ring is settled on the side. The one
 perturbation turns the side over and the ring settles on the new side. The second protocol puts the
 side back and the ring settles again; the first lets the perturbation stand. thereAndBack is the
 perturbation followed by the second protocol's answer.
choice_made: the ring is given four steps to settle after each change of the side. Four is enough from a
 settled state, by the archive's theorem as pass 186 carried it. The perturbation and the answer each
 take the settling with them.
-/
import Definitions.Def_APFPaper1_Enforce_MaintainsAgainst
import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Data.Set.Basic

set_option autoImplicit false
namespace APFPaper1.Enforce

/-- A change of state that the perturbations of the class cannot see: it leaves the side as it reads,
it takes held states to held states, and each perturbation of the class does the same after it as
before it. -/
def UnseenByPerturbations {X : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (g : X → X) : Prop :=
  (∀ x, d (g x) = d x) ∧ (∀ x, held x → held (g x)) ∧ ∀ t ∈ pert, ∀ x, t (g x) = g (t x)

/-- The protocol `p` puts a held state back up to a change the perturbations cannot see. -/
def PutsBackUpToUnseen {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X) (p : P) : Prop :=
  ∀ t ∈ pert, ∀ x, held x →
    ∃ g : X → X, UnseenByPerturbations pert held d g ∧ after p t x = g x

end APFPaper1.Enforce

namespace APFPaper5.K1
namespace SideAndRing

open LawsOfForm

/-- A side, and a ring of eight marks whose input is the side. -/
abbrev St : Type := Bool × (Fin 8 → Bool)

/-- The side is turned over and the ring settles on the new side. -/
def knock (z : St) : St := (!z.1, settle eightStep (!z.1) 4 z.2)

/-- One perturbation: `knock`. -/
def pert : Set (St → St) := {t | t = knock}

/-- A state is held when the ring is settled on the side. -/
def held (z : St) : Prop := eightStep z.1 z.2 = z.2

/-- Two protocols. The first lets the perturbation stand. The second puts the side back as it was, and
the ring settles on it. -/
def after (q : Bool) (t : St → St) (z : St) : St :=
  if q then (z.1, settle eightStep z.1 4 (t z).2) else t z

/-- The second protocol keeps a record; the first keeps none. -/
def keeps (q : Bool) : Prop := q = true

/-- The perturbation followed by the second protocol's answer. -/
def thereAndBack (z : St) : St := (z.1, settle eightStep z.1 4 (knock z).2)

end SideAndRing
end APFPaper5.K1
