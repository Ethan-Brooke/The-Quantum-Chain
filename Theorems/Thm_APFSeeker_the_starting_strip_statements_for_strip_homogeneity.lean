/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_the_starting_strip_statements_for_strip_homogeneity
title: Starting strip in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, StartingStrip159.lean and its original source and build records.
statement: Even an arbitrary predicate of all link values through a fixed column and the entire horizontal rectangle table cannot recognize the global flank condition.
-/
import Definitions.Def_APFSeeker_TheStartingStripForStripHomogeneity

set_option autoImplicit false

namespace Seeker.StartingStrip159

open APFOne APFOne.Quarter APFOne.TubesInSpace APFOne.TilingUnderH

open APFPaper1.Continuation Seeker.Rect616 Seeker.Patterns139 Seeker.Incidence139

open Seeker.StripRead147 (pattern covered everyHorizontal)

open APFPaper6.TurnRule3 (V3)

/-- The signed perpendicular loop on row zero reads the strip offset at every even column. -/
theorem readBand (d : ℤ → ℤ) (x z : ℤ) (even : x % 2 = 0) :
    vertical (links (pattern d)) x 0 z = if d x % 2 = 0 then 1 else 0 := by
  rw [verticalSum]
  simp only [xy, prescribed, eq_self, if_true]
  have odd : (x-1)%2 ≠ 0 := by omega
  simp [pattern, even, odd]

/-- One row at any chosen height suffices, with no prescribed absolute phase at its anchor. -/
theorem flankIffNeighborReads (d : ℤ → ℤ) (z : ℤ) :
    Flank142.alike (planeTurns (links (pattern d)) z) ↔
    ∀ x : ℤ, x % 2 = 0 →
      vertical (links (pattern d)) x 0 z = vertical (links (pattern d)) (x+2) 0 z := by
  rw [StripLaw148.flankIffAdjacent]
  constructor
  · intro parity x even
    rw [readBand d x z even, readBand d (x+2) z (by omega), parity x even]
  · intro reads x even
    have eq := reads x even
    rw [readBand d x z even, readBand d (x+2) z (by omega)] at eq
    have diff : (0 : ZMod 4) ≠ 1 := by decide
    by_cases a : d x % 2 = 0
    · by_cases b : d (x+2) % 2 = 0
      · exact a.trans b.symm
      · rw [if_pos a, if_neg b] at eq
        exact (diff eq.symm).elim
    · by_cases b : d (x+2) % 2 = 0
      · rw [if_neg a, if_pos b] at eq
        exact (diff eq).elim
      · omega

theorem alignedFlanks (z : ℤ) : Flank142.alike (planeTurns (links (pattern aligned)) z) := by
  exact (StripLaw148.flankIffAdjacent _ _).2 (fun _ _ => rfl)

theorem shiftedFails (s z : ℤ) (even : s % 2 = 0) :
    ¬ Flank142.alike (planeTurns (links (pattern (shiftAt s))) z) := by
  intro law
  have eq := (StripLaw148.flankIffAdjacent _ _).1 law s even
  have other : s + 2 ≠ s := by omega
  simp [shiftAt,other] at eq

/-- In the anchored native link representation, moving a positive strip leaves even the
literal link phases to its left unchanged, at every height, for all three axes. -/
theorem earlierLinks (s : ℤ) (pos : 0 < s) (k : Fin 3) (p : V3) (before : p.x ≤ s) :
    links (pattern (shiftAt s)) k p = links (pattern aligned) k p := by
  have atColumn (j : ℤ) (hj : j < s) :
      pattern (shiftAt s) j p.y = pattern aligned j p.y := by
    simp [pattern,shiftAt,aligned,ne_of_lt hj]
  unfold links
  split
  · cases hx : p.x with
    | ofNat n =>
      simp only [primitive]
      apply Finset.sum_congr rfl
      intro j hj
      apply atColumn
      have small := Finset.mem_range.mp hj
      change (j : ℤ) < s
      have thisBound := before
      rw [hx] at thisBound
      change (n : ℤ) ≤ s at thisBound
      omega
    | negSucc n =>
      simp only [primitive]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      apply atColumn
      omega
  · rfl

/-- For every finite right boundary the counterexample can be placed beyond it. The whole
horizontal reading table still agrees globally. K3 and cube closure hold on the same links. -/
theorem pastEveryBound (right : ℤ) :
    ∃ s : ℤ, right < s ∧ 2 < s ∧
      (∀ k p, p.x ≤ right → links (pattern (shiftAt s)) k p = links (pattern aligned) k p) ∧
      horizontal (links (pattern (shiftAt s))) = horizontal (links (pattern aligned)) ∧
      K3 (squareFlux (links (pattern (shiftAt s)))) ∧ closure (squareFlux (links (pattern (shiftAt s)))) ∧
      (∀ z, ¬ Flank142.alike (planeTurns (links (pattern (shiftAt s))) z)) := by
  let s := 2 * (max right 2 + 1)
  have bound : right < s := by dsimp [s]; omega
  have hi : 2 < s := by dsimp [s]; omega
  refine ⟨s, bound, hi, fun k p hp => earlierLinks s (by omega) k p (by omega), ?_,
    Models142.spatialK _ (covered _ 0), closed _, fun z => shiftedFails s z (by dsimp [s]; omega)⟩
  funext x y z
  rw [everyHorizontal,everyHorizontal]

/-- Even an arbitrary predicate of all link values through a fixed column and the
entire horizontal rectangle table cannot recognize the global flank condition. -/
theorem noBoundedDecision (right : ℤ) :
    ¬ ∃ decideFlanks : (ℤ → ℤ) → Prop,
      (∀ d e : ℤ → ℤ,
        (∀ k p, p.x ≤ right → links (pattern d) k p = links (pattern e) k p) →
        horizontal (links (pattern d)) = horizontal (links (pattern e)) →
        (decideFlanks d ↔ decideFlanks e)) ∧
      ∀ d, decideFlanks d ↔ Flank142.alike (planeTurns (links (pattern d)) 0) := by
  rintro ⟨D, localRule, correct⟩
  obtain ⟨s, _, _, before, same, _, _, fails⟩ := pastEveryBound right
  have yes := (correct aligned).2 (alignedFlanks 0)
  exact fails 0 ((correct (shiftAt s)).1 ((localRule (shiftAt s) aligned before same).2 yes))

end Seeker.StartingStrip159
