/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_TheCodebanksTableOfThreeDistinctionsAtTwoInterfaces
title: The codebank's table for its check on irreversibility: the cost of each family of three distinctions at the system's interface and at the environment's, the capacity, and the additive table of its first countermodel
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 15:09 Pacific time: "yes, pull in as much as is practiical on this",
 in answer to this seat's question "Shall I start on step 1?". A direction. No ruling.
 The numbers are copied from the codebank, apf/core.py, check_L_irr, the tables _ES, _EE and _ES_add and
 _C = Fraction(15) (this seat's local copy, sha256
 71011ab3156057304c8a98b92edfd184678bf7f3ca06fe0baed91a22dfa6b111; Sib's copy has other bytes). There the
 three distinctions are "s=system(0), e=environment(1), c=correlation(2)".
status: SUPPLIED data, copied. The three arguments say whether s, e and c are in the family. No declared
 input is consumed.
statement: costS; costE; costAdd; capacity.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/

set_option autoImplicit false

namespace APFMark.Joint.CodebankTable

/-- The cost at the system's interface of the family holding s, e, c or not. -/
def costS : Bool → Bool → Bool → Nat
  | false, false, false => 0
  | true, false, false => 4
  | false, true, false => 2
  | false, false, true => 3
  | true, true, false => 7
  | true, false, true => 10
  | false, true, true => 6
  | true, true, true => 15

/-- The cost at the environment's interface. -/
def costE : Bool → Bool → Bool → Nat
  | false, false, false => 0
  | true, false, false => 2
  | false, true, false => 4
  | false, false, true => 3
  | true, true, false => 7
  | true, false, true => 6
  | false, true, true => 10
  | true, true, true => 15

/-- The additive table of the first countermodel. -/
def costAdd : Bool → Bool → Bool → Nat
  | false, false, false => 0
  | true, false, false => 4
  | false, true, false => 2
  | false, false, true => 3
  | true, true, false => 6
  | true, false, true => 7
  | false, true, true => 5
  | true, true, true => 9

/-- The capacity at each interface. -/
def capacity : Nat := 15

end APFMark.Joint.CodebankTable
