/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_TwoWaysAtAPlace
title: Two ways at a place with marks: a joint of their two numbers, the common quarter turn, an operation on one way given by what it makes of the two unit numbers, its action on the first and on the second way of a joint, the antisymmetric joint and the joint with a reference of the same type
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. Paper 5 Technical Supplement v7.33, lines 3060 to 3066 and 3092 to 3093, read
 in the staged file: K4, "Core embeddings K4: commuting, unital, orientation-synchronized, generating;
 tensor faithfulness optional except on a Choi corner"; K5, "For every used simple input block,
 construct a tensor-faithful same-type Choi corner, local identity extension, joint positivity
 preservation, and normalization accounting." This seat's K4 files of 2026-11-13, in this tree:
 Def_APFPaper5_K4_JointCarrier (Joint, pair, jointQuarter, actOnFirst, ExtendsToJointMap) and
 Thm_APFPaper5_K4_completeness_from_composition (commuting_extends_as_map), a supplied model of
 composition on real coordinates. This seat's Def_APFPaper6_PlaceAsCarrier (heldOf, pass 81) and
 Def_APFPaper6_MarkAndMaking. The pull-back seat's STATE_OF_PLAY_the_Ks_2026-11-19, by search: K4 and K5
 "nothing typed on the foundation's data". The author's ruling of 2026-11-19 06:53 HST is about two ways
 of one thing at one mark; it is NOT a ruling on two things at once, and none is on file.
status: SUPPLIED, and not ruled. Supplied: that two ways at a place hold a joint of their two numbers,
 with the common quarter turn of either way counted as the same turn of the joint (the balanced
 product, which Paper 5 says is to be derived and not assumed); that an operation on one way acts on the
 joint and leaves the other way as it was.
statement: Joint2 is a joint of two ways: the second way's number where the first way is on the heading
 with the axis, and where it is on the heading against it. quarter is the common quarter turn of a
 number. cmul is a number times a two-part whole number. pairOf is the joint of two numbers. jadd,
 jquarter and jcmul are the sum, the common quarter turn and a multiple of a joint. opOn is the
 operation on a way that sends the two unit numbers to A and B; actFirst and actSecond are that
 operation on the first and on the second way of a joint. jweight is the weight of a joint. firstOpen
 and secondOpen say a side of the present mark can be gained by the first, or by the second, way.
 gainFirst is the joint after the first way gains a side. turnBoth turns both ways onto the next axis.
 singlet is the antisymmetric joint, choiJoint the joint with a reference of the same type, IsAnti a
 multiple of the antisymmetric joint. jointOf reads a joint as the K layer's joint of real coordinates.
 relayH and partOnH are the turn and the two makings on real coordinates.
-/
import Definitions.Def_APFPaper6_MarkAndMaking
import Definitions.Def_APFPaper6_PlaceAsCarrier
import Definitions.Def_APFPaper5_K4_JointCarrier

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWays

/-- A joint of two ways at a place: the second way's number where the first way is on the heading with
the axis, and where it is on the heading against it. -/
abbrev Joint2 : Type := Num4 × Num4

/-- The common quarter turn of a number: both of its parts turned a quarter. -/
def quarter (b : Num4) : Num4 := ⟨-b.x, b.r, -b.z, b.y⟩

/-- A number times the two-part whole number with parts `c1`, `c2`. -/
def cmul (c1 c2 : ℤ) (b : Num4) : Num4 :=
  ⟨c1 * b.r - c2 * b.x, c1 * b.x + c2 * b.r, c1 * b.y - c2 * b.z, c1 * b.z + c2 * b.y⟩

/-- The joint of two numbers. -/
def pairOf (a b : Num4) : Joint2 := (cmul a.r a.x b, cmul a.y a.z b)

def jadd (J K : Joint2) : Joint2 := (nadd J.1 K.1, nadd J.2 K.2)

/-- The common quarter turn of a joint. -/
def jquarter (J : Joint2) : Joint2 := (quarter J.1, quarter J.2)

def jcmul (c1 c2 : ℤ) (J : Joint2) : Joint2 := (cmul c1 c2 J.1, cmul c1 c2 J.2)

/-- The operation on a way that sends the unit number on the heading with the axis to `A` and the unit
number on the heading against it to `B`. -/
def opOn (A B : Num4) (q : Num4) : Num4 := nadd (cmul q.r q.x A) (cmul q.y q.z B)

/-- That operation on the first way of a joint, the second left as it was. -/
def actFirst (A B : Num4) (J : Joint2) : Joint2 :=
  (nadd (cmul A.r A.x J.1) (cmul B.r B.x J.2), nadd (cmul A.y A.z J.1) (cmul B.y B.z J.2))

/-- That operation on the second way of a joint, the first left as it was. -/
def actSecond (A B : Num4) (J : Joint2) : Joint2 := (opOn A B J.1, opOn A B J.2)

/-- The weight of a joint. -/
def jweight (J : Joint2) : ℤ := weight J.1 + weight J.2

/-- A side of the present mark can be gained by the first way. -/
def firstOpen : Bool → Joint2 → Prop
  | true, J => J.1 ≠ ⟨0, 0, 0, 0⟩
  | false, J => J.2 ≠ ⟨0, 0, 0, 0⟩

/-- A side of the present mark can be gained by the second way. -/
def secondOpen (s : Bool) (J : Joint2) : Prop := MarkWorld.SideOpen s J.1 ∨ MarkWorld.SideOpen s J.2

/-- The joint after the first way gains a side. -/
def gainFirst : Bool → Joint2 → Joint2
  | true, J => (J.1, ⟨0, 0, 0, 0⟩)
  | false, J => (⟨0, 0, 0, 0⟩, J.2)

/-- Both ways turned onto the next axis. -/
def turnBoth (J : Joint2) : Joint2 :=
  actFirst ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, -1⟩ (actSecond ⟨1, 0, 1, 0⟩ ⟨0, 1, 0, -1⟩ J)

/-- The antisymmetric joint: the first way on one heading with the second on the other, less the two
exchanged. -/
def singlet : Joint2 := (⟨0, 0, 1, 0⟩, ⟨-1, 0, 0, 0⟩)

/-- The joint of a way with a reference of the same type: both on the heading with the axis, and both
on the heading against it. -/
def choiJoint : Joint2 := (⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩)

/-- A multiple of the antisymmetric joint, not by nought. -/
def IsAnti (J : Joint2) : Prop := ∃ c1 c2 : ℤ, (c1 ≠ 0 ∨ c2 ≠ 0) ∧ J = jcmul c1 c2 singlet

/-- A joint read as the K layer's joint of real coordinates. -/
def jointOf (J : Joint2) : APFPaper5.K4.Joint :=
  ⟨(J.1.r : ℝ), (J.1.x : ℝ), (J.1.y : ℝ), (J.1.z : ℝ), (J.2.r : ℝ), (J.2.x : ℝ), (J.2.y : ℝ),
    (J.2.z : ℝ)⟩

/-- The turn to the next axis on real coordinates. -/
def relayH (h : APFPaper5.K3.Held2) : APFPaper5.K3.Held2 :=
  ⟨h.a1 - h.b2, h.a2 + h.b1, h.a1 + h.b2, h.a2 - h.b1⟩

/-- What a making leaves, on real coordinates. -/
def partOnH : Bool → APFPaper5.K3.Held2 → APFPaper5.K3.Held2
  | true, h => ⟨h.a1, h.a2, 0, 0⟩
  | false, h => ⟨0, 0, h.b1, h.b2⟩

end APFPaper6.TwoWays
