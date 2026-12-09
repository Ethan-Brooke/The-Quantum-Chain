/-
APF Foundation Ledger — definition node DRAFT (Claude seat, session EthanBrooke-01WrrBvv, 2026-11-13; not
 gated, not reviewed, not released, not built on the build box)
name: APFB06_ExtensionalJoint
title: B06's joint class as the author read it on 2026-11-13: the protocols that serve every member of a family from their own maintained sufficient support
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28:7101 (the joint class "is at present carried in the formal arm as data";
 read extensionally it is "the set of protocols that realize every member of S from their own maintained
 support"; "the formal arm is expected to adopt it"), 2777-2782 (the monotonicity proof reads the class this
 way), 2624 (support assignment of a joint protocol), 1787-1790 (ledger valuation convention). The membership
 condition is the one already inside APFPaper1.Source.familyCost and familyFeasible, word for word.
standing: ADOPTED READING. The author ruled on 2026-11-13 15:54 HST that B06's joint class is this one,
 both halves: no protocol outside it is in the class and none inside it is left out
 (RULING_joint_class_2026-11-13). This module does not change the declared input B06. In
 AmendedB06_20260914 the joint class J stays a supplied argument, and B06 is read with J set to this value.
 FOUNDATION_INPUTS is unchanged until the author installs the line drafted in that ruling record.
statement: Serves p S says p has, for each d in S, a set of its own maintained records that is sufficient
 for d and that p uses to realize d. extensionalJoint S is the set of such p. servingBills S is the set of
 their calibrated whole-resource bills.
not_claimed: any law on maintained, sufficient or usesToRealize; that a serving protocol ends where the
 members of S read true (that is a further clause, see Thm_APFB06_extensional_joint_class).
-/
import Definitions.Def_APF_B06_DeclaredInput
import Definitions.Def_APFPaper1_FamilyCost

set_option autoImplicit false
namespace APFB06

/-- `p` serves every member of `S` from its own maintained sufficient support. -/
def Serves {D P Record : Type*} (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (p : P) (S : Finset D) : Prop :=
  ∀ d ∈ S, ∃ sigma : Set Record,
    sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma

/-- The extensional joint class of `S`: the protocols that serve `S`. -/
def extensionalJoint {D P Record : Type*} (maintained : P → Set Record)
    (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)
    (S : Finset D) : Set P :=
  {p | Serves maintained sufficient usesToRealize p S}

/-- The calibrated whole-resource bills of the protocols that serve `S`. -/
def servingBills {D P R Record : Type*} (wholeResource : P → R) (calibration : R → NNReal)
    (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop)
    (usesToRealize : P → D → Set Record → Prop) (S : Finset D) : Set NNReal :=
  {t | ∃ p : P, Serves maintained sufficient usesToRealize p S ∧ calibration (wholeResource p) = t}

end APFB06
