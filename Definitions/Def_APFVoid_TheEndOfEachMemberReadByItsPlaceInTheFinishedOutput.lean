/-
name: APFVoid_TheEndOfEachMemberReadByItsPlaceInTheFinishedOutput
title: The end of each member, read by its place in the finished output
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the Paper 5 merge and paid rereads, Closet void/paper5-merge-rereads, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: definitions only.
statement: in words.
 blocks: the ends of the members, read by position. plus, minus, offers: one ring all on or all off, and three members in two orders.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ManyReadingsHeldSideBySideOnRingsOfTheirOwnAndTheOneRunThatDoesThemAll
import Theorems.Thm_APFSib_K2_on_the_rebuilt_occupant_every_merged_score_is_one_run_with_one_bill_when_the_members_are_held_side_by_side_on_rings_of_their_own

set_option autoImplicit false

namespace Astra.OriginalMergeScope

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.K1OnNRings APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K2OneRun APFSib.K1Experiments

/-- Read a chosen member's complete end using only its position and the completed
output. No reading law for families occurs in the decoder. -/
def blocks (n : ℕ) : (k : ℕ) → Outs (rings n k) → List (Outs n)
  | 0, _ => []
  | k+1, o =>
    (fun x => o (Fin.castAdd (rings n k) x.1,x.2)) ::
      blocks n k (fun x => o (Fin.natAdd n x.1,x.2))

def plus : Outs 1 := fun _ => true

def minus : Outs 1 := fun _ => false

def offers (swapped : Bool) : Members 1 :=
  if swapped then [([],minus),([],plus),([],plus)] else [([],plus),([],minus),([],plus)]

end Astra.OriginalMergeScope
