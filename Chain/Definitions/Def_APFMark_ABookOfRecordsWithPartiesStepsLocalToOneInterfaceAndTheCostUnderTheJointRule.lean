/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFMark_ABookOfRecordsWithPartiesStepsLocalToOneInterfaceAndTheCostUnderTheJointRule
title: A book of records: which interfaces are party to which record, a record own to one interface, a joint record, a step local to one interface, what is reached by local steps, and the cost of a family of interfaces at one unit a record under the joint rule
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 15:09 Pacific time: "yes, pull in as much as is practiical on this",
 in answer to this seat's question "Shall I start on step 1?". A direction. No ruling. Target T1 of THE ONE
 PLAN, and Sib's addendum of 15:01 on booking.
 The codebank, apf/core.py, check_L_irr (this seat's local copy, sha256
 71011ab3156057304c8a98b92edfd184678bf7f3ca06fe0baed91a22dfa6b111; Sib's copy has other bytes): "Admissibility
 distributes over multiple interfaces with independent budgets. Observer at Gamma_S has no access to Gamma_E.
 Operations are LOCAL to each interface." And: "Freeing this capacity requires coordinated action at both
 interfaces."
 The joint rule is the pull-back seat's (Thm_APFPaper5_K1_joint_pair_two_tables, everyPartyHeld): "a record
 is kept when every distinction party to it is held".
status: SUPPLIED definitions. That a step local to an interface changes only the records own to it is THIS
 SEAT'S TYPING of the codebank's words on locality. The codebank states the point in a comment and does not
 compute it. No declared input is consumed.
statement: ownTo; jointRec; localStep; locallyReached; keptUnder; jointCost; needBoth.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Basic

set_option autoImplicit false

namespace APFMark.Joint

variable {I R : Type}

/-- A record is own to an interface: every interface party to it is that one. -/
def ownTo (party : I → R → Prop) (i : I) (a : R) : Prop := ∀ j, party j a → j = i

/-- A joint record: one that is own to no interface. -/
def jointRec (party : I → R → Prop) (a : R) : Prop := ∀ i, ¬ ownTo party i a

/-- A step local to an interface: it changes only records own to that interface. A state says of each
record whether it is kept. -/
def localStep (party : I → R → Prop) (i : I) (x y : R → Bool) : Prop :=
  ∀ a, ¬ ownTo party i a → y a = x a

/-- Reached by a run of steps, each local to some one interface. -/
def locallyReached (party : I → R → Prop) : (R → Bool) → (R → Bool) → Prop :=
  Relation.ReflTransGen (fun x y => ∃ i, localStep party i x y)

open Classical in
/-- The records a family of interfaces keeps under the joint rule: those whose every party is in the
family. -/
noncomputable def keptUnder [Fintype R] (party : I → R → Prop) (S : Set I) : Finset R :=
  Finset.univ.filter (fun a => ∀ i, party i a → i ∈ S)

/-- The cost of a family of interfaces: one unit a record kept under the joint rule. -/
noncomputable def jointCost [Fintype R] (party : I → R → Prop) (S : Set I) : Nat :=
  (keptUnder party S).card

open Classical in
/-- The records that two families keep together and neither keeps alone. -/
noncomputable def needBoth [Fintype R] (party : I → R → Prop) (S T : Set I) : Finset R :=
  Finset.univ.filter (fun a => (∀ i, party i a → i ∈ S ∪ T) ∧
    (¬ ∀ i, party i a → i ∈ S) ∧ ¬ ∀ i, party i a → i ∈ T)

end APFMark.Joint
