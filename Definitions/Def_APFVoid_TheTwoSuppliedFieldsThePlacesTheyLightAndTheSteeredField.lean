/-
name: APFVoid_TheTwoSuppliedFieldsThePlacesTheyLightAndTheSteeredField
title: The two supplied fields, the places they light, and the steered field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: definitions only.
statement: in words.
 1. input, contact, bend, fifth, junction: the fields, the places and the fifth tick.
 2. tag, bent, supported, spot, steered: what stands there, a field with the first way at home, and the made fields.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWholeKeptSetWithATerminalWordAndAnOfferPaidInsideACapacity
import Theorems.Thm_APFVoid_with_both_lane_contacts_a_terminal_word_costs_five_and_its_new_addresses_and_no_price_buys_the_sign_there

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.NativeFringe093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ onlyAtJ tickSecond madeSecondF)

open TwoWays (Joint2 gainSecond)

open TicksBeforePair (site)

open PortFlight093 (flight packet writerAt)

open InletRelay093 (goalField Setting)

def input (opp : Bool) := goalField (if opp then .opposed else .like)

def contact (opp : Bool) : V3 := if opp then ⟨2,-4,0⟩ else ⟨0,-4,0⟩

def bend : V3 := ⟨1,-3,1⟩

def fifth (F : JField) := tickSecond 2 (tickSecond 1 (flight 1 F))

def junction : V3 := ⟨-1,-4,0⟩

def tag (opp : Bool) : Joint2 :=
  if opp then (⟨0,8,0,0⟩,⟨8,0,0,0⟩) else (⟨8,0,0,0⟩,⟨0,-8,0,0⟩)

def bent : Joint2 := (⟨0,0,0,8⟩,⟨0,0,8,0⟩)

def supported (F : JField) := ∀ p, p ≠ site → ∀ q, F p q = zeroJ

def spot (opp : Bool) := onlyAtJ site (contact opp) (tag opp)

def steered := onlyAtJ site bend bent

end Astra.NativeFringe093
