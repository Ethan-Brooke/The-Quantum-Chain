/-
name: APFVoid_on_the_original_service_a_column_is_the_sum_of_two_others_at_a_third_cell_and_no_single_reached_state_shows_the_sum_of_two_rows
title: On the original service a column is the sum of two others at a third cell, and no single reached state shows the sum of two rows
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the two-sided comparisons of 20 December, Closet void/two-sided-additivity-310-315, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 original_trials: over every word of the local service, the answers of two cells add to the answer of a third, on every reached state. Two reached states share no allowed cell, and no reached state allows exactly the cells of both.
note: So on the side of what is asked a sum is there as one question, and on the side of what is prepared the sum of two is no one state of the occupant. A family is more than one state. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_WhetherACellIsAllowedAfterALocalWordOfTheOriginalService

set_option autoImplicit false

namespace Astra.BoundaryAdditivity310

open APFOne Seeker.Probes310

open APFOne.TicksBeforePair (site)

open APFOne.FirstPairRecord (start)

open Seeker.Service097 (LocalWord)

open Seeker.Dispatch (Room)

open APFSib.Predictor (run)

private theorem value {hr : Respects 1} {s : Room} {w : LocalWord} {z : Headings}
    (v : valid 1 hr s w z) (j : Cell) : admission s w j = bit z j := by
  have eq := (answer le_rfl v j).2.2.1
  unfold admission bit
  rw [eq]
  cases showAt z j <;> simp

private theorem columns (z : Headings) :
    bit z 1 + bit z 2 = bit z 4 := (by decide +kernel : ∀ y : Headings, bit y 1 + bit y 2 = bit y 4) z

private theorem disjoint (j : Cell) : bit (six 1) j + bit (six 5) j ≤ 1 :=
  (by decide +kernel : ∀ k : Cell, bit (six 1) k + bit (six 5) k ≤ 1) j

private theorem no_row (z : Headings) (h : aligned z) :
    ∃ j : Cell, bit z j ≠ bit (six 1) j + bit (six 5) j := by
  rw [← reconstruct z h]
  exact (by decide +kernel : ∀ u : Code, ∃ j : Cell,
    bit (decode u) j ≠ bit (six 1) j + bit (six 5) j) (bits z)

/-- The positive column sum is an actual third cell. BB and DD have
    disjoint cell supports, yet no reached aligned row is their sum. -/
theorem original_trials (e : Bool) (m : Seeker.Contact.Memory) (p : Headings) (l : List Seeker.RingTest.D) :
    let s := start site e m
    let w := extend (word p) l
    let bb := word (seed 1)
    let dd := word (seed 5)
    (admission s w 1 + admission s w 2 = admission s w 4) ∧
    (∀ j, admission s bb j + admission s dd j ≤ 1) ∧
    ∃ j, admission s w j ≠ admission s bb j + admission s dd j := by
  intro s w bb dd
  let hr := each_distinction_of_the_one_world_is_fixed_by_what_can_follow 1 le_rfl
  have h := advance le_rfl (beginAt 1 le_rfl hr e m p) l
  have b := beginAt 1 le_rfl hr e m (seed 1)
  have d := beginAt 1 le_rfl hr e m (seed 5)
  change (admission s (extend (word p) l) 1 + _ = _) ∧ _
  dsimp only [w,bb,dd,s]
  simp only [value h,value b,value d,(each 1).1,(each 5).1]
  exact ⟨columns _,disjoint,no_row _ (alignedRun l _ (prepared p))⟩

end Astra.BoundaryAdditivity310
