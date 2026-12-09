/-
A check beside the tree, not a tree file (builder, 2026-12-08). It imports the bridge of record, so it does not
pass the author's test of 07:44, and it is not filed in the tree. It shows that row 486's retyped bridge, with
no knock at a point, is the bridge of record at nought links: the same run, ticks, reach and readings, for every
list with no making. The weight of an effect and the two matrices are defined from these word for word.
-/
import Definitions.Def_APFOne_TheBridgeAtNoughtLinksOnTheOneWorldItsStepsTheTickTheCommonKnockAndTheOccupantsKnockAtAPointItsMeasurementsEffectsMixturesReadingsAndMatrices
import Definitions.Def_APFBridge_OneWayAtAPlaceAsPaper5sFragmentMixturesOfNumbersHeldThereAndWordsReadAtEveryPlaceAndSide
import Theorems.Thm_APFSib_the_grids_tick_read_through_quarter_turn_links_carries_a_quarter_turn_made_place_by_place_and_no_tick_through_links_carries_a_side_exchange

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

namespace APFOne.BridgeAtNoughtCheck

open APFOne.BridgeAtNought (Step run ticks reach reading row)

/-- The filed steps carried to row 486's steps; a making, which no measurement has, is dropped. -/
def ofOld : List APFOne.Mirror.OneStep → List Step
  | [] => []
  | .tick k :: l => .tick k :: ofOld l
  | .make _ _ :: l => ofOld l
  | .knock :: l => .knock :: ofOld l

/-- Nought links. -/
def nought : APFOne.Quarter.LinksQ := fun _ _ => 0

theorem noMake_tail (st : APFOne.Mirror.OneStep) (l : List APFOne.Mirror.OneStep)
    (h : APFBridge.NoMake (st :: l)) : APFBridge.NoMake l :=
  fun s hs => h s (List.mem_cons_of_mem _ hs)

theorem the_run_agrees (l : List APFOne.Mirror.OneStep) (hl : APFBridge.NoMake l) :
    ∀ ψ, APFOne.Mirror.runThrough nought l ψ = run (ofOld l) ψ := by
  induction l with
  | nil => intro ψ; rfl
  | cons st l ih =>
    intro ψ
    have hl' := noMake_tail st l hl
    cases st with
    | tick k =>
      show APFOne.Mirror.runThrough nought l (tickThrough k (fun _ => 0) ψ) = run (ofOld l) (tickField k ψ)
      rw [at_even_links_the_tick_through_links_is_the_grids_tick]; exact ih hl' _
    | make q s => exact absurd rfl (hl _ (List.mem_cons_self) q s)
    | knock => exact ih hl' _

theorem the_ticks_agree (l : List APFOne.Mirror.OneStep) : APFBridge.ticks l = ticks (ofOld l) := by
  induction l with
  | nil => rfl
  | cons st l ih => cases st <;> simp [APFBridge.ticks, ticks, ofOld, ih]

theorem the_reach_agrees (l : List APFOne.Mirror.OneStep) (hl : APFBridge.NoMake l) :
    ∀ S, APFBridge.reach S l = reach S (ofOld l) := by
  induction l with
  | nil => intro S; rfl
  | cons st l ih =>
    intro S
    have hl' := noMake_tail st l hl
    cases st with
    | tick k => exact ih hl' _
    | make q s => exact absurd rfl (hl _ (List.mem_cons_self) q s)
    | knock => exact ih hl' _

theorem the_readings_agree (l : List APFOne.Mirror.OneStep) (hl : APFBridge.NoMake l) (p q : V3) (s : Bool)
    (v : Num4) : APFBridge.reading nought l p q s v = reading (ofOld l) p q s v := by
  unfold APFBridge.reading reading
  rw [the_run_agrees l hl]

theorem the_rows_agree (l : List APFOne.Mirror.OneStep) (hl : APFBridge.NoMake l) (p q : V3) (s : Bool) :
    APFBridge.row nought l p q s = row (ofOld l) p q s := by
  unfold APFBridge.row row
  rw [the_run_agrees l hl, the_run_agrees l hl]
  rfl

end APFOne.BridgeAtNoughtCheck
