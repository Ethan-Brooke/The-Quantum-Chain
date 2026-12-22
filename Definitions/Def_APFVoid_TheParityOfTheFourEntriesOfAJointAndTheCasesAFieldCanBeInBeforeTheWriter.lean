/-
name: APFVoid_TheParityOfTheFourEntriesOfAJointAndTheCasesAFieldCanBeInBeforeTheWriter
title: The parity of the four entries of a joint, and the cases a field can be in before the writer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. home, corners, uniform, evenField, rot: the home joint, entry parities, and a field turned.
 2. casesFor: the field is a turn of the start, or even, or in Seeker 126's form.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_every_native_word_preserves_the_integer_axis_of_each_joint_corner
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings
import Theorems.Thm_APFVoid_exactly_one_of_eight_offers_runs_from_the_one_packet_field_and_the_held_phase_reaches_the_second_port_and_the_writer_at_three_epsilon

set_option autoImplicit false

namespace Astra.FixedReference093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2)

open APFPaper6.TwoWaysGrid (JField zeroJ swapJ gainPair tickFirst tickSecond madePairF)

open APFOne.OccupiedFlight (charge)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (keys Room)

open Seeker.Phase126 (Valid axis gather)

open Seeker.Ports093 (port93)

open Astra.PortFlight093 (seed)

open Astra.PortDelivery093 (start)

abbrev home := FirstPairRecord.rawJoint false

/-- Parity of the real plus imaginary part of each of the four complex entries. -/
def corners (d : ℤ) (j : Joint2) : Prop :=
  (j.1.r+j.1.x)%2=d ∧ (j.1.y+j.1.z)%2=d ∧ (j.2.r+j.2.x)%2=d ∧ (j.2.y+j.2.z)%2=d

def uniform (F : JField) := ∀ p q, ∃ d, corners d (F p q)

def evenField (F : JField) := ∀ p q, corners 0 (F p q)

def rot (n : Fin 4) (F : JField) : JField := fun p q => turnJ^[n.val] (F p q)

local instance (d : ℤ) (j : Joint2) : Decidable (corners d j) := by unfold corners; infer_instance

local instance (b : Bool) (j : Joint2) : Decidable (axis b j) := by
  cases b <;> unfold axis <;> infer_instance

/-- Follow the field of interest and a second field through exactly the same fragments.
    The latter may be a formal summand on which a physical writer guard does not open. -/
def casesFor (B F A G : JField) : Prop :=
  (∃ k, F = rot k B ∧ G = rot k A) ∨ evenField F ∨ ∃ t, Valid t F

end Astra.FixedReference093
