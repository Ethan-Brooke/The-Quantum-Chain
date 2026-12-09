/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_the_one_worlds_grid_sits_inside_the_variant_as_its_even_links_no_word_changes_a_link_and_at_even_links_what_can_follow_is_the_same_in_both
title: Step 1. The one world's grid sits inside the variant as its states with every link even: no fragment and no word of the variant changes a link; at even links a fragment runs and leaves as in the grid, a word runs as in the grid, and what can follow at a bill no more than capacity is the same in both, at the occupant among them
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-27 06:18 Pacific: "Proceed" (step 1 of the plan of pass 231).
 Def_APFOne_TheVariantsStepAndWhatCanFollowInIt. Def_APFPaper1_ContinuationWords (Executes, Cont).
 Def_APFPaper6_TheTieAsAWord (runs, act, step, InClass).
status: Every statement is about the SUPPLIED variant of the grid half and the one world's grid. Nothing is
 derived from the inputs. What is shown: every result about what can follow in the grid holds of the
 variant at even links. Not shown: the variant at other links as a world of the declared forms, and the
 join with the marks.
statement: in words.
 1. No fragment of the variant changes a link.
 2. Along any word of the variant the links stay as they were.
 3. At even links a fragment runs in the variant exactly when it runs in the grid, and leaves the grid's
    result with the links still even.
 4. At even links a word runs in the variant exactly as in the grid.
 5. At even links what can follow at a bill no more than capacity is the same in the variant and in the grid.
 6. So at the variant's occupant what can follow is what can follow the grid's occupant.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheVariantsStepAndWhatCanFollowInIt
import Definitions.Def_APFPaper6_TiedGridSourceData

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper1.Continuation

namespace APFOne.Linked

/-- 1. No fragment of the variant changes a link. -/
theorem in_the_variant_no_fragment_changes_a_link {g h : APFPaper6.TiedGrid.Ctx}
    (f : APFPaper6.TiedGrid.Fr g h) (x : SL) : (actL f x).2 = x.2 := by
  cases f <;> rfl

/-- 2. Along any word of the variant the links stay as they were. -/
theorem along_any_word_of_the_variant_the_links_stay {g h : APFPaper6.TiedGrid.Ctx}
    (w : Word APFPaper6.TiedGrid.Fr g h) (x z : SL) (hw : Executes stepL w x z) : z.2 = x.2 := by
  induction w generalizing x with
  | nil => exact (congrArg Prod.snd hw).symm
  | cons f w ih =>
    obtain ⟨y, ⟨-, rfl⟩, hy⟩ := hw
    rw [ih _ hy, in_the_variant_no_fragment_changes_a_link]

/-- 3. At even links a fragment runs and leaves as in the grid. -/
theorem at_even_links_a_fragment_runs_and_leaves_as_in_the_grid {g h : APFPaper6.TiedGrid.Ctx}
    (f : APFPaper6.TiedGrid.Fr g h) (x : APFPaper6.TiedGrid.St) :
    (runsL f (evenAt x) ↔ APFPaper6.TiedGrid.runs f x) ∧
      actL f (evenAt x) = evenAt (APFPaper6.TiedGrid.act f x) := by
  cases f with
  | mkPair p u =>
    refine ⟨?_, ?_⟩
    · show APFPaper6.TwoWaysGrid.pairOpen (xor u false) (x.2 p p) ↔ APFPaper6.TwoWaysGrid.pairOpen u (x.2 p p)
      rw [Bool.xor_false]
    · show ((Function.update x.1 (APFPaper6.TiedGrid.pairRec g p u) true,
        APFPaper6.TwoWaysGrid.madePairF p (xor u false) x.2), fun _ _ => false) = _
      rw [Bool.xor_false]
      rfl
  | rd _ _ _ => exact ⟨Iff.rfl, rfl⟩
  | rdPair _ _ => exact ⟨Iff.rfl, rfl⟩
  | mk _ _ _ => exact ⟨Iff.rfl, rfl⟩
  | tick1 => exact ⟨Iff.rfl, rfl⟩
  | tick2 => exact ⟨Iff.rfl, rfl⟩

/-- 4. At even links a word runs in the variant exactly as in the grid. -/
theorem at_even_links_a_word_runs_in_the_variant_as_in_the_grid {g h : APFPaper6.TiedGrid.Ctx}
    (w : Word APFPaper6.TiedGrid.Fr g h) (x : APFPaper6.TiedGrid.St) (z : SL) :
    Executes stepL w (evenAt x) z ↔ ∃ y, z = evenAt y ∧ Executes APFPaper6.TiedGrid.step w x y := by
  induction w generalizing x with
  | nil =>
    constructor
    · intro h; exact ⟨x, h.symm, rfl⟩
    · rintro ⟨y, rfl, rfl⟩; rfl
  | cons f w ih =>
    obtain ⟨hr, ha⟩ := at_even_links_a_fragment_runs_and_leaves_as_in_the_grid f x
    constructor
    · rintro ⟨y, ⟨h1, rfl⟩, h2⟩
      rw [ha] at h2
      obtain ⟨y', rfl, h3⟩ := (ih _).1 h2
      exact ⟨y', rfl, _, ⟨hr.1 h1, rfl⟩, h3⟩
    · rintro ⟨y, rfl, y', ⟨h1, rfl⟩, h3⟩
      refine ⟨_, ⟨hr.2 h1, rfl⟩, ?_⟩
      rw [ha]
      exact (ih _).2 ⟨y, rfl, h3⟩

/-- 5. At even links what can follow at a bill no more than capacity is the same in the variant and in the grid. -/
theorem at_even_links_what_can_follow_is_the_same_in_the_variant_and_in_the_grid (C : NNReal)
    (g : APFPaper6.TiedGrid.Ctx) (x : APFPaper6.TiedGrid.St) (w : WordFrom APFPaper6.TiedGrid.Fr g) :
    InClassL C g (evenAt x) w ↔ APFPaper6.TiedGrid.InClass C g x w := by
  unfold InClassL APFPaper6.TiedGrid.InClass Cont
  constructor
  · rintro ⟨⟨z, hz⟩, hb⟩
    obtain ⟨y, -, hy⟩ := (at_even_links_a_word_runs_in_the_variant_as_in_the_grid w.2 x z).1 hz
    exact ⟨⟨y, hy⟩, hb⟩
  · rintro ⟨⟨y, hy⟩, hb⟩
    exact ⟨⟨evenAt y, (at_even_links_a_word_runs_in_the_variant_as_in_the_grid w.2 x _).2 ⟨y, rfl, hy⟩⟩, hb⟩

/-- 6. At the variant's occupant what can follow is what can follow the grid's occupant. -/
theorem at_the_variants_occupant_what_can_follow_is_the_grids (C : NNReal) (p0 : V3)
    (g : APFPaper6.TiedGrid.Ctx) (w : WordFrom APFPaper6.TiedGrid.Fr g) :
    InClassL C g (occL p0) w ↔ APFPaper6.TiedGrid.InClass C g (APFPaper6.TiedGrid.occ p0) w :=
  at_even_links_what_can_follow_is_the_same_in_the_variant_and_in_the_grid C g _ w

end APFOne.Linked
