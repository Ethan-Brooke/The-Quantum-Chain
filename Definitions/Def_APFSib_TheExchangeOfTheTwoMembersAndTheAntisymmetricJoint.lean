/-
APF Foundation Ledger — private research, Sib
name: APFSib_TheExchangeOfTheTwoMembersAndTheAntisymmetricJoint
title: The exchange of the two members and the antisymmetric joint
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (20 Dec 13:18): "Yes", to this seat's offer of 13:15 to type where the three premises of the
 native joint-test packet (Closet 4790e09) come from, after his questions: "Coarse graining? We have epsilon here -
 that should help. Does positivity come with additivity? And darkness will come from that pair?"
status: definitions only.
statement: Supplied definitions.
 1. exchangeM: the exchange of the two members on the joint, taking corner (j, l) to corner (l, j).
 2. antiJoint: ring 0 of the first with ring 1 of the second, less ring 1 of the first with ring 0 of the second.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_PhaseAndCoordinateOutcomesOnTheJointTheBlockedReferencesAndTheSupportPremisesThatFixTheJointTests

set_option autoImplicit false

namespace APFSib.ThePremises

open Matrix Complex APFSib.SumsOfPairs

/-- 1. The exchange of the two members on the joint. -/
def exchangeM : Matrix J J ℂ := Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- 2. The antisymmetric joint. -/
def antiJoint : J → ℂ := pair (Pi.single 0 1) (Pi.single 1 1) - pair (Pi.single 1 1) (Pi.single 0 1)

end APFSib.ThePremises
