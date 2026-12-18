/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_TwoLoopsSharingALinkFourMembersFiveLinksTurnsAndRecords
title: Two loops sharing a link: four members, five links, the turns at members, and the records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 13:40: "yes", to this seat's offer: "I can type it on the 27 November file's
 own terms: the outer loop is the sum, and two odd loops cancel. It would be the chain's first statement of how
 hidden information combines." The 27 November file is
 Thm_APFB06_on_a_ring_with_a_turn_at_each_member_no_record_that_every_turn_keeps_can_give_a_member_a_side_the_loop_is_held_with_every_member_raw_and_an_odd_loop_leaves_no_section
 (the author, 2026-11-27 05:03 Pacific), on Def_APFB06_LocalTurnsOnARingAndASquareOfReadingsOfAPair. This file
 widens its ring of three to two rings of three that share one link, in the same terms.
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs here.
statement: in words.
 1. A state: a side for each of four members, and a value for each of five links.
 2. The ends of each link. Link 0 joins members 0 and 1, link 1 joins 1 and 2, link 2 joins 2 and 0, link 3 joins 2
    and 3, link 4 joins 3 and 0. Link 2 is shared: it belongs to both loops.
 3. A string along a link: the side at one end, the link, and the side at the other end, added (as on the ring).
 4. The first loop: links 0, 1 and 2, round members 0, 1, 2. The second loop: links 2, 3 and 4, round members 0, 2,
    3. The outer loop: links 0, 1, 3 and 4, round all four members, the shared link left out.
 5. A turn at a member: that member turned over, with every link at it (as on the ring).
 6. The records: of each loop, of the outer loop, of each string, and of each member's side; and a record that
    every turn keeps.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFB06_JointByTheTie
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace APFSib.TwoLoops

/-- A state: a side for each of four members, and a value for each of five links. -/
abbrev GS2 : Type := (Fin 4 → Bool) × (Fin 5 → Bool)

/-- One end of each link. -/
def endA : Fin 5 → Fin 4
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 2
  | _ => 3

/-- The other end of each link. -/
def endB : Fin 5 → Fin 4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 3
  | _ => 0

def memberSide : Fin 4 → GS2 → Bool := fun i x => x.1 i

def linkValue : Fin 5 → GS2 → Bool := fun k x => x.2 k

/-- A string along link `k`: the side at one end, the link, and the side at the other end, added. -/
def string (k : Fin 5) (x : GS2) : Bool := xor (xor (x.1 (endA k)) (x.2 k)) (x.1 (endB k))

/-- The first loop: links 0, 1 and 2. -/
def loopA (x : GS2) : Bool := xor (xor (x.2 0) (x.2 1)) (x.2 2)

/-- The second loop: links 2, 3 and 4. -/
def loopB (x : GS2) : Bool := xor (xor (x.2 2) (x.2 3)) (x.2 4)

/-- The outer loop: links 0, 1, 3 and 4, the shared link left out. -/
def outer (x : GS2) : Bool := xor (xor (xor (x.2 0) (x.2 1)) (x.2 3)) (x.2 4)

/-- Whether link `k` has member `i` at an end. -/
def touches (i : Fin 4) (k : Fin 5) : Bool := decide (endA k = i ∨ endB k = i)

/-- Turn member `i` over, with every link at it. -/
def localTurn (i : Fin 4) (x : GS2) : GS2 :=
  (fun j => if j = i then !x.1 j else x.1 j, fun k => xor (x.2 k) (touches i k))

/-- The records. -/
inductive Rec2
  | loopAIs (b : Bool)
  | loopBIs (b : Bool)
  | outerIs (b : Bool)
  | stringIs (k : Fin 5) (b : Bool)
  | sideIs (i : Fin 4) (b : Bool)
  deriving DecidableEq

def allows2 : Rec2 → GS2 → Prop
  | .loopAIs b, x => loopA x = b
  | .loopBIs b, x => loopB x = b
  | .outerIs b, x => outer x = b
  | .stringIs k b, x => string k x = b
  | .sideIs i b, x => x.1 i = b

instance (r : Rec2) (x : GS2) : Decidable (allows2 r x) := by
  cases r <;> unfold allows2 <;> infer_instance

/-- A record that every turn at a member keeps. -/
def UnseenByLocalTurns (r : Rec2) : Prop := ∀ (i : Fin 4) (x : GS2), allows2 r x → allows2 r (localTurn i x)

end APFSib.TwoLoops
