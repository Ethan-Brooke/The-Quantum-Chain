/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFPaper5_K1_PutBackAsFarAsRunsOfPerturbationsCanTell
title: A second typing of the reading that a keeper puts a held state back as far as the perturbations can tell: what it leaves is held, and no run of perturbations of the class tells it from the state as it was
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 06:39 Pacific time ("Yes"), given to this seat's question "Shall I
 bring the crossing and the wave into this world next?" A direction. No ruling. The reading typed is the
 one the author ruled on 2026-11-25, 19:39 Pacific
 (RULING_the_keeper_puts_a_held_state_back_as_far_as_the_perturbations_can_tell_2026-11-25), which this
 seat first typed at pass 189 as Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee.
 FOUNDATION_INPUTS is not consumed.
standing: two definitions. A TYPING CHOICE of this seat, not ruled. The form of pass 189 asks for a change
 of state that every perturbation of the class does the same after as before. This form asks only for
 what that gave: that no run of perturbations tells the two states apart by the side read. It is the
 weaker form (Thm_APFPaper5_K1_the_wave_without_end_needs_only_...). Which of the two the ruling means
 is not settled by this file.
statement: definitions only, and no claim.
contents: ToldApartByNoRun: no run of perturbations of the class tells one state from another by the side
 read. PutsBackAsFarAsRunsCanTell: a protocol's answer to a perturbation of the class leaves a held state
 held and told apart from it by no run.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee

set_option autoImplicit false
namespace APFPaper1.Enforce

/-- No run of perturbations of the class tells `y` from `x` by the side read. -/
def ToldApartByNoRun {X : Type*} (pert : Set (X → X)) (d : X → Bool) (y x : X) : Prop :=
  ∀ ts : List (X → X), (∀ t ∈ ts, t ∈ pert) →
    d (List.foldr (fun t z => t z) y ts) = d (List.foldr (fun t z => t z) x ts)

/-- The protocol `p` puts a held state back as far as runs of perturbations can tell: what its answer
leaves is held, and no run of perturbations of the class tells it from the state as it was. -/
def PutsBackAsFarAsRunsCanTell {X P : Type*} (pert : Set (X → X)) (held : X → Prop) (d : X → Bool)
    (after : P → (X → X) → X → X) (p : P) : Prop :=
  ∀ t ∈ pert, ∀ x, held x → held (after p t x) ∧ ToldApartByNoRun pert d (after p t x) x

end APFPaper1.Enforce
