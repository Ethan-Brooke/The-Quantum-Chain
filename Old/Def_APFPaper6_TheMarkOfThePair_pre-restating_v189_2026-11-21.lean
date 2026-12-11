/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-20; not gated, not reviewed)
name: APFPaper6_TheMarkOfThePair
title: The mark of the pair: a mark with the two sides "the two ways are on the same side" and "the two ways are on opposite sides", a making that gains one of its sides at a place, a joint held at one pair of places only, and two ways tied at a place
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author's word of 2026-11-20 07:49 HST, "Proceed", to this seat's line
 "Next I would add something that ties two ways, since without it the world can never make the joints
 the ruling is about." His ruling of 2026-11-20 00:55 HST on what two things at a place hold. The
 pull-back seat's records on joint records, as a project search returned them:
 RULING_joint_records_count_2026-11-17, TEE_UP_K1_score_with_joint_records_2026-11-14,
 MEMO_pullbacks_pass37_K1_owed_items_2026-11-14, NOTE_are_pairs_special_2026-11-14; they concern the
 records a pair needs in the cost ledger, and the pull-back seat's answer there is that the joint record
 is not what links two things. Codebank v24.3, the names of checks only (check_L_singlet_Gram,
 check_T_substrate_anchor_entangled_state, check_L_Einstein_from_entanglement,
 check_L_metric_from_entanglement_data, check_T_ym_meaningful_spectrum_is_singlet_gapped); their bodies
 were NOT read. This seat's Def_APFPaper6_TwoWaysAtAPlace, Def_APFPaper6_TwoWaysWorld and
 Def_APFPaper6_TwoWaysOnTheGrid, which this joins.
status: SUPPLIED, and not ruled. Supplied: that there is a making that gains a side of the mark of the
 pair and gains no side of either way's own mark. It is NOT claimed to be the cost ledger's joint
 record. It is NOT yet a fragment of the world's words: it has no record and no bill here.
statement: gainPair is what a gain of a side of the mark of the pair leaves: with true, the part of the
 joint on which the two ways are on the same side of their present marks; with false, the part on which
 they are on opposite sides. pairOpen says that side can be gained. onlyAtJ is a joint held at one pair
 of places and nothing anywhere else. tiedAt is the antisymmetric joint with both ways at one place.
 madePairF is what a making of the mark of the pair at a place leaves on the grid, both ways at that
 place; openPairAt says a side of it can be gained there.
-/
import Definitions.Def_APFPaper6_TwoWaysOnTheGrid

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFPaper6.TwoWaysGrid

/-- What a gain of a side of the mark of the pair leaves. With `true`: the first way on the heading
with its axis and the second on the heading with its axis, together with both on the headings against.
With `false`: one on the heading with and the other on the heading against, both ways round. -/
def gainPair : Bool → TwoWays.Joint2 → TwoWays.Joint2
  | true, J => (⟨J.1.r, J.1.x, 0, 0⟩, ⟨0, 0, J.2.y, J.2.z⟩)
  | false, J => (⟨0, 0, J.1.y, J.1.z⟩, ⟨J.2.r, J.2.x, 0, 0⟩)

/-- A side of the mark of the pair can be gained. -/
def pairOpen (u : Bool) (J : TwoWays.Joint2) : Prop := gainPair u J ≠ zeroJ

/-- A joint held at one pair of places, and nothing held anywhere else. -/
def onlyAtJ (p0 q0 : V3) (J : TwoWays.Joint2) : JField := fun p q =>
  if p = p0 ∧ q = q0 then J else zeroJ

/-- Two ways tied at a place: the antisymmetric joint with both ways there. -/
def tiedAt (p0 : V3) : JField := onlyAtJ p0 p0 TwoWays.singlet

/-- What a making of the mark of the pair at a place leaves: both ways at that place, on the side
gained. -/
def madePairF (p : V3) (u : Bool) (Ψ : JField) : JField := onlyAtJ p p (gainPair u (Ψ p p))

/-- A side of the mark of the pair can be gained at a place. -/
def openPairAt (p : V3) (u : Bool) (Ψ : JField) : Prop := pairOpen u (Ψ p p)

end APFPaper6.TwoWaysGrid
