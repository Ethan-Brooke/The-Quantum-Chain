/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-16; not
 gated, not reviewed, not released, not bundled, not built in the ledger repo, not built on the build
 machine)
name: APFPaper5_K2_Hold
title: A hold, as defined: a map of states that rearranges the listed distinctions by a permutation of the list, each on one side or the other, and keeps K1's table
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
ruling: the author, 2026-11-16 15:09 HST, "5-12 as advised", call 8 of TEE_UP_open_decisions_2026-11-16
 (RULING_calls_5_to_12_as_advised_2026-11-16): K2's two hold readings become definitions of a hold: a hold
 draws nothing, and a hold keeps K1's table. Before it: 2026-11-13 15:43 HST, "Under a hold, distinctions
 aren't drawn or erased, just rearranged."; 2026-11-14 11:33 HST, "They are correct", on NothingDrawn and
 StillHeldAfter (RULING_hold_readings_2026-11-14, seat 01WrrBvu); 2026-11-15 13:23 HST, "yes, hold keeps
 table" (RULING_hold_keeps_table_2026-11-15).
source: Def_APFPaper5_K2_HoldScore (RearrangesFamily, KeepsTable); the builder seat's
 Def_APFB02_HoldOnDistinctions (NothingDrawn, StillHeldAfter). Paper 5 Supplement v7.33:396-420.
standing: A DEFINITION, this seat's typing of the ruling. Two clauses. The first is "draws nothing" with
 its witness written out, as in RearrangesFamily, and with the rearrangement a PERMUTATION of the list.
 The permutation is this seat's choice and is flagged: it is what the theorems that use an inverse already
 take, and Thm_APFPaper5_K2_hold_as_defined shows it is the same as the third adopted reading, "B02 is
 still true after a hold", once B02's second sentence holds. The second clause is KeepsTable.
definition:
 - IsHold reads dist G h sigma flip: after the map h of states, each listed distinction reads what the
   listed distinction sigma of it read before, on one side or the other; sigma is a permutation of the
   list; and the table G has the same entry on two distinctions and on the two they are rearranged from.
codebank: its hold is a different thing and is NOT identified with this one. apf/hold_cost_dominance.py:
 "the hold: co-present coherent survey, zero booking until the single commit".
 apf/commutative_no_unresolved_hold.py (check_L_commutative_no_unresolved_hold): in a commutative algebra
 "the off-diagonal 'hold' content" of a state "is invisible to the whole algebra". This definition says
 only what a hold does to the listed distinctions and to K1's table: the recorded side. It has no clause
 on what a hold bills, and none on what is held unrecorded.
not claimed: that this is all a hold is. That any word of any world runs as a hold, other than the empty
 word. That the table is K1's ruled score: G is a parameter. Anything about a side: a side does not enter
 the table. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived.
no structure, no class, no Prop-valued field.
-/
import Definitions.Def_APFPaper5_K2_HoldScore
import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

namespace APFPaper5.K2

universe uI uX uD
variable {ι : Type uI}

/-- A hold of a listed family, against a table: a map of states that rearranges the listed distinctions by
a permutation of the list, each on one side or the other, and keeps the table. -/
def IsHold {X : Type uX} {D : Type uD} (reads : D → X → Bool) (dist : ι → D) (G : ι → ι → ℝ)
    (h : X → X) (sigma : Equiv.Perm ι) (flip : ι → Bool) : Prop :=
  RearrangesFamily reads dist h (sigma : ι → ι) flip ∧ KeepsTable G (sigma : ι → ι)

end APFPaper5.K2
