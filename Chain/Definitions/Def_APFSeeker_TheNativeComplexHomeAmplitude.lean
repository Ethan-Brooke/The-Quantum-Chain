/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheNativeComplexHomeAmplitude
title: The two native home components as one complex number
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 116 home-gain calculation and original FlightSymbol.gain.
status: Exact reading on the supplied original native flight.
statement: Combine the real and imaginary entries of the integer home gain.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheNativeReflectionAndFiniteFieldSymbolOfTheOriginalFlight
import Mathlib.Data.Complex.Basic

set_option autoImplicit false

namespace Seeker.Gain118

/-- Read the complete pair of integer components in the native complex frame. -/
def amplitude (n : ℕ) : ℂ :=
  ((FlightSymbol.gain n).1 : ℂ) + ((FlightSymbol.gain n).2 : ℂ) * Complex.I

end Seeker.Gain118

