/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-13; not
 gated, not reviewed, not released, not built on the build box)
name: APFB06_AlignmentHoldsRelation
title: The reading of "irreducibly joint" of 2026-11-12, tied to an alignment: its held family contains a tested task that needs a new record over a nonempty rest
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Author ruling of 2026-11-12 (RULING_eight_decisions_2026-11-12, item 1, as recorded in
 DRAFT_FOUNDATION_INPUTS_B06_irreducibly_joint_line_2026-11-12: an irreducibly joint alignment is one whose
 carried family is actually held and whose relation is itself a tested task that needs a new record).
 Def_APFB06_HeldRelation (NeedsNewRecord, HeldRelationExists: stated on the FamilyCost vocabulary, with no
 mention of any alignment). Def_APFB06_PhysicalDomain (heldDistinctions).
standing: the predicate of an ADOPTED READING. The author ruled on 2026-11-13 17:23 HST that every actual
 joint alignment holds a relation and that the relation is among the distinctions it carries
 (RULING_held_relation_reading_2026-11-13). The reading is not part of the Lean form of B06 and is carried
 as a hypothesis beside it; FOUNDATION_INPUTS is unchanged until the author installs the line drafted in
 that ruling record. This module does not change the declared input or Def_APFB06_HeldRelation. It says of
 ONE alignment what HeldRelationExists says of no alignment in particular.
statement: AlignmentHoldsRelation says the alignment's held family, written as raw distinctions, contains a
 task r and a nonempty family S not containing r, with r tested and support-novel over S.
not_claimed: that r is "the relation between" the members of S in any further sense (the ledger has no
 typed notion of that); the two admissibility clauses of NeedsNewRecord (under B06 they follow, see
 Thm_APFB06_held_relation_of_occupancy); any disturbance that defeats the pair.
-/
import Definitions.Def_APFB06_PhysicalDomain
import Definitions.Def_APFPaper1_FamilyCost

set_option autoImplicit false
namespace APFB06

open APFPaper1.Source

/-- The alignment holds a relation: a tested member of its held family is support-novel over a nonempty
family of other members. -/
def AlignmentHoldsRelation {X Q P R Record : Type*} (Cont : X → Q → Prop)
    (Delta : (X → Bool) → Prop) [DecidableEq {d : X → Bool // Delta d}]
    (hresp : ∀ (d : {d : X → Bool // Delta d}) (x y : X), Cont x = Cont y → d.val x = d.val y)
    (wholeResource : P → R) (calibration : R → NNReal) (maintained : P → Set Record)
    (sufficient : P → Set Record → {d : X → Bool // Delta d} → Prop)
    (usesToRealize : P → {d : X → Bool // Delta d} → Set Record → Prop)
    (tested : {d : X → Bool // Delta d} → Prop)
    (a : OriginalAlignment Cont (physicalDomain Cont Delta hresp)) : Prop :=
  ∃ (S : Finset {d : X → Bool // Delta d}) (r : {d : X → Bool // Delta d}),
    S.Nonempty ∧ r ∉ S ∧ insert r S ⊆ heldDistinctions Cont Delta hresp a ∧ tested r ∧
    supportNovel wholeResource calibration maintained sufficient usesToRealize S r

end APFB06
