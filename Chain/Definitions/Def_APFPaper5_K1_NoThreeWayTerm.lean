/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, pass 337, 2026-12-01; not gated, not reviewed)
name: APFPaper5_K1_NoThreeWayTerm
title: K1's clause that the cost has no three-way term
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-12-01 20:14 Pacific: "Sure under k1", to this seat's question "do you hold that the cost
 has no three-way term, to go under K1?". The ruling record of 2026-11-27 05:27 (calls 26 to 28): "if he holds it,
 it goes under K1". K1's cross form (APFPaper5.K1.crossForm, Paper 5 Supplement v7.33:271-350), of which this is
 the clause that the cross form adds in each place.
standing: a DEFINITION, the wording of a K1 clause on a supplied score q on a group whose sums do not depend on
 order. Defining it asserts nothing. That it holds of a given score is a hypothesis wherever it is used. It is not
 one of the six inputs and FOUNDATION_INPUTS is not changed.
statement: NoThreeWayTerm q: for every three things, the score of the three together with the score of each alone
 equals the scores of the three pairs: q (a + b + c) + q a + q b + q c = q (a + b) + q (a + c) + q (b + c).
-/
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic

set_option autoImplicit false
namespace APFPaper5.K1

/-- **K1's clause: no three-way term.** The score of three together, with each alone, equals that of the three
pairs. -/
def NoThreeWayTerm {M : Type} [AddCommGroup M] (q : M → ℝ) : Prop :=
  ∀ a b c : M, q (a + b + c) + q a + q b + q c = q (a + b) + q (a + c) + q (b + c)

end APFPaper5.K1
