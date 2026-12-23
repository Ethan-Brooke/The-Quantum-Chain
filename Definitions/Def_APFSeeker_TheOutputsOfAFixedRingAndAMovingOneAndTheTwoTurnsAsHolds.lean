/-
name: APFSeeker_TheOutputsOfAFixedRingAndAMovingOneAndTheTwoTurnsAsHolds
title: The outputs of a fixed ring and a moving one and the two turns as holds
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 363 (Closet seeker/363), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Compatible, output, exchange, rotate. Changed over and one of them reversed.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFBuilder_K1OnHeldRingsHoldsThatKeepATableWithSignsTheRecordsAnOutputNeedsAndAnOutputReadAgainstOneMoreRing
import Definitions.Def_APFSeeker_TwoOrdersOfThirteenEventsOnARingAndWhatIsCountedAlongThem
import Theorems.Thm_APFSeeker_Two_orders_of_the_same_thirteen_events_with_crossings_in_the_same_places_and_the_same_gates_tried_bring_a_ring_one_quarter_turn_on_and_one_quarter_turn_back

set_option autoImplicit false

namespace Order363

open LawsOfForm CausalOrder OwnMotion

open APFPaper5.K1.SideAndRing (St held knock)

open APFSib.MobiusOccupant.ContextHoldReach (Outs cknock rearr)

abbrev Compatible (f : Outs 2 → Outs 2) :=
  APFSib.MobiusOccupant.ContextHoldReach.Respects f

def output (r u : St) : Outs 2 := fun p =>
  let t := if p.1 = 0 then r else u
  t.2 (if p.2 then 7 else 3)

def exchange : Equiv.Perm (Fin 2 × Bool) where
  toFun p := (p.1,if p.1 = 0 then p.2 else !p.2)
  invFun p := (p.1,if p.1 = 0 then p.2 else !p.2)
  left_inv := by rintro ⟨i,j⟩; fin_cases i <;> cases j <;> rfl
  right_inv := by rintro ⟨i,j⟩; fin_cases i <;> cases j <;> rfl

/-- Actual signed output rearrangements in Sib's ContextHoldReach language. -/
def rotate (b : Bool) : Outs 2 → Outs 2 :=
  rearr exchange (fun p => if p.1 = 0 then false else p.2 == b)

open APFBuilder.K1OnHeldRings (sg KeepsSigned knockPerm knockSign)

end Order363
