/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 140
name: APFSeeker_ThePaidIncidenceForSignedCircuitRecords
title: Paid incidence in the signed circuit records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 140, PaidIncidence140.lean and its original source and build records.
statement: One map of faces into actual grid records, separating simultaneously incident faces at each place. This is a statement of representability, not acquisition.
-/
import Theorems.Thm_APFSeeker_two_closed_link_fields_with_one_turn_sense_disagree_on_unique_square_incidence
import Theorems.Thm_APFSeeker_the_held_grid_statements_for_held_ring_and_original_service

set_option autoImplicit false

namespace Seeker.PaidIncidence140

open APFOne APFOne.TurnWriter

open APFOne.TicksBeforePair (site)

open APFPaper6.TiedGrid (Rc pairRec)

open APFOne.SibsFluxClosure (LinksQ)

open APFOne.TubesInSpace (K3 corner3)

open Seeker.Dispatch (keys)

open Seeker.Incidence139

abbrev Face := Fin 3 × Place

abbrev pairKey : Rc := pairRec (0, 0) site false

def incident (L : LinksQ) (p : Place) (a : Face) : Prop :=
  squareFlux L a.1 a.2 ≠ 0 ∧ corner3 p a.1 a.2

def covered (L : LinksQ) : Prop := ∀ p, ∃ a, incident L p a

/-- One map of faces into actual grid records, separating simultaneously incident
faces at each place. This is a statement of representability, not acquisition. -/
def localReading (L : LinksQ) (read : Face → Rc) : Prop :=
  (∀ p a, incident L p a → inlE gTwo (read a) ∈ keys) ∧
  ∀ p a b, incident L p a → incident L p b → read a = read b → a = b

noncomputable def posted (faces : Finset Face) (read : Face → Rc) : Finset (Rec gTwo) := by
  classical
  exact faces.image (fun a => inlE gTwo (read a))

end Seeker.PaidIncidence140
