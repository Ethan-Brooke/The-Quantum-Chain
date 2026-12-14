/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_TheNegationForRegisteredLocalActions
title: Negation in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, Negation146.lean and its original source and build records.
statement: Defines negation data for registered local actions, in the original packet's stated domain.
-/
import Theorems.Thm_APFSeeker_the_trial_exchange_statements_for_registered_local_actions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFPaper6.TwoWaysGrid (madeF madeFirstF madeSecondF JField onlyAtJ gainPair zeroJ)

namespace Seeker.Exchange146

def neg {g : Ctx} (x : St g) : St g := CornerScalar.state (-1,0) x

end Seeker.Exchange146
