/-
name: APFSeeker_TwoOrdersOfThirteenEventsOnARingAndWhatIsCountedAlongThem
title: Two orders of thirteen events on a ring and what is counted along them
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 363 (Closet seeker/363), 22 December 2026; research, carried under record 196. It rests on APF SEO's studies, which are carried
 on the author's word to the builder of 23 December, 13:15, "Put the seo studies on the tree, it's ok if they are public". Definitions are placed apart
 from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: order, selectG, change, run, changed, work, valid, advance. An event is a crossing or a choice of gates to refresh.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_TheOutputsOfAContextOfNHeldRingsARearrangementTheCommonKnockARingPermutationWithEachRingKnockedAndTheRingsPhases
import Definitions.Def_APFSeeker_OneCrossingAndOneRound
import Theorems.Thm_APFSeeker_For_a_ring_with_a_history_of_safe_crossings_and_a_waiting_input_gate_one_question_after_two_orders_tells_whether_two_opposite_starts_stay_apart_for_all_delays

set_option autoImplicit false

namespace Order363

open LawsOfForm OwnMotion PhaseRetention

open APFPaper5.K1.SideAndRing (St held knock)

def order (back : Bool) : List ℕ :=
  if back then [0,255,255, 0,204,209,51, 0,238,221,34,255,204]
  else         [0,255,255, 0,51,221,34, 0,238,204,209,255,204]

def selectG (k : ℕ) : Blank362.Selection := fun i => k.testBit i.val

def change (z : St) (k : ℕ) : St :=
  if k = 0 then CompletionStudy.flip z
  else (z.1, Blank362.refresh z.1 z.2 (selectG k))

def run (l : List ℕ) (z : St) := l.foldl change z

def changed (x y : Gates) :=
  ((List.finRange 8).filter (fun i => x i != y i)).length

def work (z : St) : List ℕ → ℕ
  | [] => 0
  | k :: l => changed z.2 (change z k).2 + work (change z k) l

/-- Check each event, including the first return to a held state.
    The incoming drive must wake a formerly quiet input gate.
    Every requested refresh changes at least one value. -/
def valid (z : St) : List ℕ → Bool
  | [] => decide (eightStep z.1 z.2 = z.2)
  | k :: l =>
    let t := change z k
    (if k = 0 then decide (uptake z) else decide (t.2 ≠ z.2)) &&
    (l.isEmpty || decide (eightStep t.1 t.2 ≠ t.2)) &&
    valid t l

def advance (back : Bool) (z : St) :=
  if back then knock (knock (knock z)) else knock z

end Order363
