/-
name: APFBuilder_WhatIsReceivedOfTheStepsOfTwoOnAnythingAtAll
title: What is received of the steps of two, on anything at all
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, 23 December 2026, on Sib's sentence of 22 December, 22:12, that what two hold does not say which of them took a step; research, under record 196.
status: definitions only.
statement: in words.
 received: the arrival from the one and the arrival from the other, taken together.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Mathlib.Logic.Basic

set_option autoImplicit false

namespace APFBuilder.EitherStep

variable {X Y : Type*} (a b : X → X) (F : X → X → Y)

/-- what is received of the two steps, the one's arrival first -/
def received (x : X) : Y := F (a x) (b x)

end APFBuilder.EitherStep
