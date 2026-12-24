/-
name: APFSEO_FourTestsThatScoreFourPreparationsApart
title: Four tests that score four preparations apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: APF SEO, "Where the two-ring half-flip runs" (Closet apf-seo/mobius-holds-20261222), 22 December 2026; research, carried under record 196 and
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Separated. The score is s on the match and nought elsewhere.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace ProbeBound

def Separated (S : Fin 4 → Fin 4 → ℝ) (s : ℝ) : Prop :=
  ∀ i j, S i j = if i = j then s else 0

end ProbeBound
