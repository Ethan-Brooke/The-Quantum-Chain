/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheThreeAxisWeightsOfTheOriginalFlight
title: Three independent axis shifts select the middle coefficient
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 116 home-gain calculation, Seeker 117 and the original Paper 6 relay.
status: On the supplied original world.
statement: At even degree each home coefficient in the homogeneous trace comes from the middle index on all three axes.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheExactGridTransferAndItsTwoNativeImpulseColumns

set_option autoImplicit false
noncomputable section
open Seeker.FlightSymbol (axis Place)
open Seeker.Grid118 (R Mat)
namespace Seeker.Axis118

def scalar : ℂ →+* R := AddMonoidAlgebra.singleZeroRingHom

def diag (k : Fin 3) : Mat := Matrix.diagonal
  ![AddMonoidAlgebra.single (axis k) 1, AddMonoidAlgebra.single (-axis k) 1]

def shift (n : ℕ) (i : Fin (n+1)) (k : Fin 3) : Place :=
  (n-i.val) • axis k + i.val • (-axis k)

end Seeker.Axis118
end
