/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 139
name: APFSeeker_the_same_strip_round_holds_on_links_with_different_square_incidence
title: The same local forward and backward strip rounds and their sum act on each nonzero face in both incidence examples
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 139 at 87a9ab9d8ee7f31488adacdef21f203220aca9e7; original declarations in StripLaw139; Builder pass 608, section 3.
statement: The same local forward and backward strip rounds and their sum act on each nonzero face in both incidence examples.
-/
import Definitions.Def_APFSeeker_TheTwoSignedPartsOfAField
import Theorems.Thm_APFSeeker_two_closed_link_fields_with_one_turn_sense_disagree_on_unique_square_incidence

set_option autoImplicit false

namespace Seeker.StripLaw139

open Seeker.Incidence139 APFOne.TubesInSpace APFOne.SibsFluxClosure
open APFOccupant.StripForm APFPaper6.TurnRule3 APFSib.Links

theorem activeRound (r : ZMod 4) (h : r = 1) (b : Bool) (q : Num4) :
    part b (iPow r q) = APFOccupant.StripForm.round (part b q) ∧
    part b (iPow (-r) q) = roundBack (part b q) ∧
    part b (iPow r q) + part b (iPow (-r) q) = bothWays (part b q) := by
  subst r
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h3 : (-(1 : ZMod 4)).val = 3 := by decide
  cases b <;>
    simp [part, iPow, h1, h3, Function.iterate_succ_apply', iTurn, turnInPlace, qmul,
      APFOccupant.StripForm.round, roundBack, crossOne, reenter, bothWays]

/-- The same local two-sense law holds on every nonzero plaquette of either network.
    Cube closure and the positive hand hold on both; global one-circuit incidence differs. -/
theorem sameStripDifferentIncidence :
    let carries := fun L : LinksQ =>
      ∀ (n : Fin 3) (p : Place), squareFlux L n p ≠ 0 →
        ∀ (b : Bool) (q : Num4),
          part b (iPow (squareFlux L n p) q) = APFOccupant.StripForm.round (part b q) ∧
          part b (iPow (-(squareFlux L n p)) q) = roundBack (part b q) ∧
          part b (iPow (squareFlux L n p) q) + part b (iPow (-(squareFlux L n p)) q) =
            bothWays (part b q)
    carries dense ∧ carries sparse ∧ closure (squareFlux dense) ∧ closure (squareFlux sparse) ∧
      ¬ K3 (squareFlux dense) ∧ K3 (squareFlux sparse) := by
  intro carries
  obtain ⟨hc,hs,fd,fs,hn,hp⟩ := incidentControl
  exact ⟨fun n p nz b q => activeRound _ ((fd n p).resolve_left nz) b q,
         fun n p nz b q => activeRound _ ((fs n p).resolve_left nz) b q,hc,hs,hn,hp⟩

end Seeker.StripLaw139
