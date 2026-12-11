/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-07; not gated, not reviewed)
name: APFOne_at_nought_links_one_step_at_one_place_a_knock_or_row_450s_gathered_number_tells_a_ways_number_from_its_mirror_where_no_step_and_the_same_step_at_every_place_do_not
title: At nought links, one step at one place, a knock or row 450's gathered number, inserted once into six
 ticks, tells a way's number from its mirror at the origin. With no step, or with the same step at every
 place, the two read alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-07 20:37 Pacific: "See latest - seeker and sin making
 headway - consider formalization on t he tree". A direction; not a ruling. Sib's MSG 226 (20:22), section 2,
 and her check file CheckOnePlaceThatDoesNotGoRound.lean (c54675f9…068d): her three theorems are statements
 1 to 3 here, retyped on this seat's run with any step, with her values. The Seeker's MSG 040 (R3, an exact
 integer check from her description, not Lean) gave the same values and the other part's 16 and 16, which are
 statement 4 here. Row 450 (the builder, 6 December) for the gathered number and the order of the axes.
 Already on file and used: Sib, 27 November, at_even_links_the_tick_through_links_is_the_grids_tick, so the
 grid's tick is the tick through nought links; her check file of MSG 225 states the same and is not a new row.
status: PROVED by evaluation, of the definitions on file. SUPPLIED: the grid's tick, the knock, and the step,
 which is inserted by hand. Each statement is about one run from one start, read at one place.
statement: in words. Start with a way's number only at the origin: (1, 1), or its mirror (1, -1), meaning the
 part on the first heading 1 and on the second 1 or -1. Run six ticks at nought links, along the second, third
 and first axes, twice. Read the weight of the first heading's part at the origin.
 1. With no step, both read 16.
 2. With one knock at the place (-1, -1, -1) only, just before the fourth tick, they read 20 and 4.
 3. With that place multiplied once from the near side by row 450's gathered number, the number with parts 2,
    -2, 0, 0, just before the fourth tick, they read 18 and 50.
 4. In the runs of statements 1 to 3, the second heading's part reads 16 and 16.
 5. With the knock at every place just before the fourth tick, both parts read 16 and 16. With the gathered
    number at every place there, both parts read 128 and 128.
note: What it shows. At nought links, which is the world of marks' own tick, a step taken at one place and not
 at the rest tells a number from its mirror at the origin (statements 2 and 3); the same step at every place
 does not (statement 5). On file, no word at even links tells a number from its mirror. The step of
 statement 3 is row 450's gathered number, the eighth turn of a round up to size. So, as Sib reads it, the
 eighth turn per round would be seen as soon as one place does not take it. This is her reading, typed here
 only as the witnesses above. WHAT IT DOES NOT SHOW. That any place of any world on file takes such a step,
 or is held against the round. That the step is admitted, or at what price. That it gives the complex unit
 from the bridge's effects. The tube form's pattern. Anything at any other start, place, tick or count of
 ticks: Sib's machine search over 343 places is not typed. No lane. No claim that the transfer is forced, that
 the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their
 clauses, is discharged.
-/
import Definitions.Def_APFOne_ARunOfTicksAtNoughtLinksWithOneStepAtOnePlaceInsertedOnceAndTheWeightOfAPartAtTheOriginThatItLeaves

set_option autoImplicit false

namespace APFOne.OnePlaceStep

open APFPaper6.TurnRule3 APFSib.Links

/-- **1. With no step, the number and its mirror both read 16.** -/
theorem with_no_step_the_number_and_its_mirror_read_alike :
    partWeightAtOrigin true (runWithStepAt iTurn ⟨0, 0, 0⟩ 6 99 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩)) = 16 ∧
      partWeightAtOrigin true
        (runWithStepAt iTurn ⟨0, 0, 0⟩ 6 99 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩)) = 16 := by
  constructor <;> decide

/-- **2. One knock at one place tells the number from its mirror: 20 and 4.** -/
theorem one_knock_at_one_place_tells_the_number_from_its_mirror :
    partWeightAtOrigin true
        (runWithStepAt iTurn ⟨-1, -1, -1⟩ 6 3 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩)) = 20 ∧
      partWeightAtOrigin true
        (runWithStepAt iTurn ⟨-1, -1, -1⟩ 6 3 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩)) = 4 := by
  constructor <;> decide

/-- **3. Row 450's gathered number at one place tells the number from its mirror: 18 and 50.** -/
theorem the_gathered_number_at_one_place_tells_the_number_from_its_mirror :
    partWeightAtOrigin true
        (runWithStepAt gathered ⟨-1, -1, -1⟩ 6 3 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩)) = 18 ∧
      partWeightAtOrigin true
        (runWithStepAt gathered ⟨-1, -1, -1⟩ 6 3 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩)) = 50 := by
  constructor <;> decide

/-- **4. In those runs the second heading's part reads 16 and 16.** -/
theorem in_those_runs_the_second_headings_part_reads_alike :
    (partWeightAtOrigin false
        (runWithStepAt iTurn ⟨0, 0, 0⟩ 6 99 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩)) = 16 ∧
      partWeightAtOrigin false
        (runWithStepAt iTurn ⟨0, 0, 0⟩ 6 99 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩)) = 16) ∧
    (partWeightAtOrigin false
        (runWithStepAt iTurn ⟨-1, -1, -1⟩ 6 3 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩)) = 16 ∧
      partWeightAtOrigin false
        (runWithStepAt iTurn ⟨-1, -1, -1⟩ 6 3 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩)) = 16) ∧
    (partWeightAtOrigin false
        (runWithStepAt gathered ⟨-1, -1, -1⟩ 6 3 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩)) = 16 ∧
      partWeightAtOrigin false
        (runWithStepAt gathered ⟨-1, -1, -1⟩ 6 3 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩)) = 16) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide

/-- **5. The same step at every place leaves the number and its mirror reading alike on both headings.** -/
theorem the_same_step_at_every_place_leaves_them_alike :
    (∀ s : Bool, partWeightAtOrigin s
        (runWithStepEverywhere iTurn 6 3 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩)) = 16 ∧
      partWeightAtOrigin s
        (runWithStepEverywhere iTurn 6 3 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩)) = 16) ∧
    (∀ s : Bool, partWeightAtOrigin s
        (runWithStepEverywhere gathered 6 3 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, 1, 0⟩)) = 128 ∧
      partWeightAtOrigin s
        (runWithStepEverywhere gathered 6 3 (APFPaper6.MarkGrid.onlyAt ⟨0, 0, 0⟩ ⟨1, 0, -1, 0⟩)) = 128) := by
  refine ⟨fun s => ?_, fun s => ?_⟩ <;> cases s <;> constructor <;> decide

end APFOne.OnePlaceStep
