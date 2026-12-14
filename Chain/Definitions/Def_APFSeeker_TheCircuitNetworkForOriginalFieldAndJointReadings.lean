/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheCircuitNetworkForOriginalFieldAndJointReadings
title: Circuit network in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, CircuitNetwork141.lean and its original source and build records.
statement: Distinct corners of one actual unit square sharing two coordinates. These are the boundary edges, in either direction.
-/
import Theorems.Thm_APFSeeker_two_closed_link_fields_with_one_turn_sense_disagree_on_unique_square_incidence

set_option autoImplicit false

namespace Seeker.CircuitNetwork141

open APFOne.TubesInSpace (corner3 K3 up)

open Seeker.Incidence139 (Place meetingForcesSame)

open Relation (ReflTransGen)

abbrev Face := Fin 3 × Place

abbrev Flux := Fin 3 → Place → ZMod 4

def incident (f : Flux) (p : Place) (a : Face) : Prop :=
  f a.1 a.2 ≠ 0 ∧ corner3 p a.1 a.2

/-- The maximal move confined to a single turned square, even allowing its diagonal.
    In particular, ordinary boundary moves are included. -/
def sameSquare (f : Flux) (p q : Place) : Prop :=
  ∃ a, incident f p a ∧ incident f q a

/-- An index for the unique geometrical square, including its normal.
    This is an identification in the supplied geometry, not an observation procedure. -/
noncomputable def faceOf {f : Flux} (h : K3 f) (p : Place) : Face :=
  (h p).exists.choose

/-- The only inter-circuit edges used here are endpoints of the supplied
    interaction itself, projected to their two unique squares. -/
def betweenFaces {f : Flux} (h : K3 f) (edge : Place → Place → Prop) (a b : Face) : Prop :=
  ∃ p q, faceOf h p = a ∧ faceOf h q = b ∧ edge p q

/-- Distinct corners of one actual unit square sharing two coordinates.
    These are the boundary edges, in either direction. -/
def perimeter (f : Flux) (p q : Place) : Prop :=
  sameSquare f p q ∧ p ≠ q ∧
    (p.2 = q.2 ∨ (p.1 = q.1 ∧ p.2.2 = q.2.2) ∨ (p.1 = q.1 ∧ p.2.1 = q.2.1))

end Seeker.CircuitNetwork141
