/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheMiddleCoefficientOfTheRelay
title: The middle coefficient of the relay
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 116 home-gain calculation, Seeker 117 and the original Paper 6 relay.
status: On the supplied original world.
statement: The middle coefficient in even degree is zero or an explicit central binomial coefficient.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheHomogeneousPowerOfATwoByTwoTransfer
import Mathlib.Data.Complex.Basic

set_option autoImplicit false
noncomputable section
open Polynomial
namespace Seeker.Middle118

def relay : Matrix (Fin 2) (Fin 2) ℂ := !![1,Complex.I;1,-Complex.I]

def mid (r : ℕ) : Fin (2*r+1) := ⟨r, by omega⟩

def center (r : ℕ) : ℂ := Sym118.mat (2*r) relay (mid r) (mid r)

end Seeker.Middle118
end
