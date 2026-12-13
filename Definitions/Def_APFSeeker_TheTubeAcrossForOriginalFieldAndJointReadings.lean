/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 141
name: APFSeeker_TheTubeAcrossForOriginalFieldAndJointReadings
title: Tube across in the original field and joint readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 141, TubeAcross141.lean and its original source and build records.
statement: This is Builder's all-word predicate with exactly its displacement parameter exposed. At the original two-step cell it is definitionally his predicate.
-/
import Theorems.Thm_APFOne_with_the_occupants_knock_the_same_quarter_turn_everywhere_a_word_with_it_counts_four_at_the_checkerboards_origin_and_nought_one_cell_over_and_the_tube_form_reads_every_word_alike

set_option autoImplicit false

namespace Seeker.TubeAcross141

open APFPaper6.TurnRule3 APFPaper6.MarkGrid

open APFOne.AWaysCarrying APFOne.TheHandOfAPlace APFOne.TheKnockTellsTheCell

def zero : V3 := ⟨0,0,0⟩

def west : V3 := ⟨-1,0,0⟩

def adjacent : Fin 3 → V3 := ![⟨1,0,0⟩,⟨0,1,0⟩,⟨1,1,0⟩]

def probe : List WorldStep := [.tick 0,.tick 1,.tick 0,.tick 1,.tick 0]

/-- The same native tick word, identical input and output side, with both
    placement and readout address translated by one grid unit (or their diagonal). -/
noncomputable def count (a : V3) : ℝ :=
  Complex.normSq (readRow tubeLinks (moveWord a probe) (shiftV zero a) (shiftV west a) false 0)

def field (a : V3) : Num4 := runW tubeLinks (moveWord a probe)
  (onlyAt (shiftV zero a) ⟨1,0,0,0⟩) (shiftV west a)

/-- This is Builder's all-word predicate with exactly its displacement parameter
    exposed. At the original two-step cell it is definitionally his predicate. -/
def countsAlike (a : V3) : Prop :=
  ∀ (l : List WorldStep) (p q : V3) (s : Bool) (j : Fin 2),
    Complex.normSq (readRow tubeLinks (moveWord a l) (shiftV p a) (shiftV q a) s j) =
      Complex.normSq (readRow tubeLinks l p q s j)

end Seeker.TubeAcross141
