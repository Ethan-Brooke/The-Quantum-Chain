/-
APF Foundation Ledger — definition node (Sib, Closet research, 2026-12-15; not gated, not reviewed)
name: APFSib_AWaysNumberTimesAGaussianIntegerAndAStateOfTheMarkWorldWithItsNumberSoMultiplied
title: A way's number times a Gaussian integer, and a state of the mark world with its number so multiplied
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-15 12:01 Pacific: "C first then a", on the TEE_UP by Sib of 08:26, call K5-R
 (c): check what the world's kept records tell apart among a way's numbers.
status: DEFINITIONS (supplied, no premise).
statement: in words.
 1. `gmul a b q`: a way's number q, each of its two parts (r + x i and y + z i) multiplied by the Gaussian
    integer a + b i.
 2. `gmulSt a b x`: a state of the mark world, its six records as they are, its number so multiplied.
note: Research packet, Closet; not a count change. No lane. No claim that the transfer is forced, that the carrier
 gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is
 discharged.
-/
import Definitions.Def_APFPaper6_MarkAndMaking

set_option autoImplicit false

namespace APFSib.KFiveReading

open APFPaper6.TurnRule3 APFPaper6.MarkWorld

/-- A way's number, each of its two parts multiplied by the Gaussian integer `a + b i`. -/
def gmul (a b : ℤ) (q : Num4) : Num4 :=
  ⟨q.r * a - q.x * b, q.r * b + q.x * a, q.y * a - q.z * b, q.y * b + q.z * a⟩

/-- A state of the mark world, its records as they are, its number multiplied by `a + b i`. -/
def gmulSt (a b : ℤ) (x : St) : St := (x.1, gmul a b x.2)

end APFSib.KFiveReading
