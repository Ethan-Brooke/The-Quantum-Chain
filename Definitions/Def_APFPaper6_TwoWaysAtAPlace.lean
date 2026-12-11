/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_TwoWaysAtAPlace
title: Two ways at a place with marks: a joint of their two numbers, the common quarter turn, an operation on one way given by what it makes of the two unit numbers, its action on the first and on the second way of a joint, the antisymmetric joint and the joint with a reference of the same type
inputs_revision: 2026-11-20.2
restated: 2026-11-21 17:44 HST, for bundle v189, by the seat that wrote this file (session
 EthanBrooke-01WrrBvu), on the author's words of 2026-11-21 17:32 HST: "You are right: Please read
 claude/TEE_UP_the_rest_of_the_recent_work_two_batches_of_this_seats_files_and_what_the_builder_seats_files_need_2026-11-21
 in the project, section 5, and prepare your 242 files for upload." Section 5 of that page, which is the
 pull-back seat's, says: "a file whose header names an earlier revision is restated before any upload, in a
 bundle on the author's word".
 (RULING_prepare_the_242_files_for_upload_as_section_5_of_the_tee_up_sets_out_2026-11-21.)
 HEADER ONLY. Every line after this comment is the file as in this seat's bundles v179 to v188 (sha256
 449641b62f50d01226fa3c25069167b9ce0fbfd4f8a6df742b3ba00bb5d00a9f), kept in Old/ as
 Def_APFPaper6_TwoWaysAtAPlace_pre-restating_v189_2026-11-21.lean. No declaration is changed. THE RESTATED
 BYTES ARE NOT RELEASED. This file is a DRAFT: not gated, not reviewed, not released.
 Changed in this header: the revision named on the inputs_revision line, which was 2026-11-18.3, and this
 entry. Nothing else.
 WHAT WAS INSTALLED SINCE 2026-11-18.3, in the words of the installed file (FOUNDATION_INPUTS revision
 2026-11-20.2, sha256 05c831bf6e786f168d9a9f0bb366b496388bd049960e9df3ca0acad8680d6252, revision_history,
 field "change"):
 - 2026-11-20.2: "Four items. (1) B06: after its first four sentences, six sentences are replaced by four and
 three are kept word for word, with amendment_20261120; the new sentences are: "To draw a distinction is to
 keep its record: each distinction has one record, the same in every protocol, and a protocol draws the
 distinction exactly when it keeps that record." "Every process pays epsilon for each record it keeps, and
 nothing else, where epsilon is positive and fixed by the context." "In every context some protocol draws no
 distinction." "The occupant draws exactly its family, and every part of that family is drawn alone by some
 protocol." (2) B03 is retired as an input and kept as a derived statement; its entry moves word for word to
 historical_identifiers. (3) B05 likewise. (4) B07a and B07b each gain a note,
 note_20261120_protocol_binding; their wording, scope and forms are unchanged. B01, B02 and B04 are
 unchanged. The commitments are six: B01, B02, B04, B06, B07a, B07b. These are the four items of proposed
 revision 2026-11-18.1, which was drafted against revision 2026-11-17.4 and never installed, drawn again on
 revision 2026-11-18.3 with one word changed: the third new sentence says "process" where it said "protocol".
 A first redrawing, proposed revision 2026-11-20.1, was not installed and is superseded by this one; no
 sentence of any commitment differs between the two."
 WHAT THE CODE OF THIS FILE RESTS ON, from its imports followed through to Mathlib: 24 modules of the two
 seats and the repository. None of them is a declared-input module (a module named
 Def_APF_B.._DeclaredInput..), so its code uses no declared form of an input and none of B03 or B05.
 HOW TO READ THE REST OF THIS HEADER: it is left as written against revision 2026-11-18.3. Where it names
 2026-11-18.3 or an earlier revision as the one in force, counts eight commitments or eight declared forms,
 calls B03 or B05 an input, speaks of B06 by sentences as they then stood, or says that a wording or a
 revision now in the list above is proposed or not installed: that was so when it was written and is to be
 read against the list above.
 NOT SAID BY THIS ENTRY: that any theorem of this file follows from the inputs at revision 2026-11-20.2, or
 that a supplied world of this file is a world of them. Each theorem stands as before, on its named
 hypotheses or on its supplied world. The gate policy in force (2026-11-20.inputs.1, sha256
 5e9f3ec3cfa6c9a0a0b28549d13370c31ef78de38272ac6391efeac472f9a4aa) says of earlier acceptances: "immutable;
 dependency compatibility must be established separately; no stale-basis waiver". This entry establishes no
 such compatibility. Proposed revision 2026-11-20.3 is NOT installed. No lane; no claim that the transfer is
 forced, that the carrier gap is closed or narrowed, or that Born is derived.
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
