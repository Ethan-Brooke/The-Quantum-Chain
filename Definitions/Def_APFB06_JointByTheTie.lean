/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFB06_JointByTheTie
title: Joint by the tie: a group of distinctions whose relation the occupant holds while every member is left with no side, so that the two ways of giving any member a side tie
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-26 21:41 Pacific: "A group of raw distinction can carry
 information about its closed system of relationships if their a2 cost is tied - or something close to
 that is what it's all about." His word of 21:46 Pacific, "Proceed with 1-3, Check that it works with
 quantum and gauge", to this seat's sharpening: a group is irreducibly joint when a relation among its
 members is held while each member's side is left at a tie that A2 can't break. A direction. No ruling.
 Def_APFPaper1_RecordOccupant (allowed, HasSide, NoSide, SpeaksOnlyOf: the occupant's record form and raw
 form, an adopted reading of 2026-11-14). Def_APFB06_AlignmentHoldsRelation (the ruled reading of
 "irreducibly joint", 2026-11-12 and 2026-11-13). Thm_APFB07_ties_under_unit_cost.
 RULING_joint_records_count_2026-11-17. RULING_held_is_said_relative_to_the_records_the_occupant_keeps_way_B_2026-11-26.
 RULING_jointness_stops_at_pairs_2026-11-14.
status: SUPPLIED definitions, a candidate typing of the author's words of 21:41. Not ruled. It does not
 replace the ruled reading, Def_APFB06_AlignmentHoldsRelation, and changes no declared input. The tie is
 not part of the definition: that a member with no side leaves two ways of giving it a side, each one
 record more and so of equal cost under B06's epsilon for each record, is proved in
 Thm_APFB06_joint_by_the_tie_a_raw_member_leaves_a_tie_a_relation_held_with_every_part_open_needs_a_record_of_the_whole_and_held_differences_close.
 Nothing here says that jointness stops at pairs or that it does not.
statement: in words.
 1. ReadsOnly: q is a reading of the group S; potential states alike on every member of S read q alike.
 2. TellsApart: q tells some two potential states apart.
 3. ReadingHeld: the occupant keeping K holds q at b; some potential state is allowed and every allowed
    one reads q as b.
 4. AllSidesOpen: every combination of sides of the family F is the sides of some allowed state.
 5. JointByTheTie: q reads only S, tells states apart, is held, and every member of S has no side.
 6. WhollyJointByTheTie: joint by the tie, and every proper part of S has every combination of sides open.
 7. differ: whether two distinctions read a state differently.
 8. Pins: the record r allows exactly the states that read d as b.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. A joint record is not claimed to be, or to give, entanglement (ruling record of
 2026-11-17).
-/
import Definitions.Def_APFPaper1_RecordOccupant

set_option autoImplicit false

namespace APFB06.ByTheTie

open APFPaper1.RecordOccupant

variable {X D Rec : Type*}

/-- 1. A reading of the group `S`: potential states alike on every member read alike. -/
def ReadsOnly (reads : D → X → Bool) (S : Finset D) (q : X → Bool) : Prop :=
  ∀ x y : X, (∀ e ∈ S, reads e x = reads e y) → q x = q y

/-- 2. The reading tells some two potential states apart. -/
def TellsApart (q : X → Bool) : Prop := ∃ x y : X, q x ≠ q y

/-- 3. The occupant keeping `K` holds the reading `q` at `b`. -/
def ReadingHeld (allows : Rec → X → Prop) (K : Finset Rec) (q : X → Bool) (b : Bool) : Prop :=
  (allowed allows K).Nonempty ∧ ∀ x ∈ allowed allows K, q x = b

/-- 4. Every combination of sides of the family `F` is among the allowed states. -/
def AllSidesOpen (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec) (F : Finset D) :
    Prop :=
  ∀ f : D → Bool, ∃ u ∈ allowed allows K, ∀ e ∈ F, reads e u = f e

/-- 5. Joint by the tie: the group's reading is held and every member is left with no side. -/
def JointByTheTie (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec) (S : Finset D)
    (q : X → Bool) : Prop :=
  ReadsOnly reads S q ∧ TellsApart q ∧ (∃ b, ReadingHeld allows K q b) ∧
    ∀ d ∈ S, NoSide reads allows K d

/-- 6. Wholly joint by the tie: joint by the tie, and every proper part of the group is fully open. -/
def WhollyJointByTheTie (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec)
    (S : Finset D) (q : X → Bool) : Prop :=
  JointByTheTie reads allows K S q ∧ ∀ F : Finset D, F ⊂ S → AllSidesOpen reads allows K F

/-- 7. Whether two distinctions read a state differently. -/
def differ (reads : D → X → Bool) (d e : D) : X → Bool := fun x => xor (reads d x) (reads e x)

/-- 8. The record `r` pins `d` at side `b`. -/
def Pins (reads : D → X → Bool) (allows : Rec → X → Prop) (d : D) (r : Rec) (b : Bool) : Prop :=
  ∀ x : X, allows r x ↔ reads d x = b

end APFB06.ByTheTie
