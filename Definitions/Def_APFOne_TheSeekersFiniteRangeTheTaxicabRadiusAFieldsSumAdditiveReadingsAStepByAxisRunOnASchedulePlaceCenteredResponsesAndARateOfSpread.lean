/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-08; not gated, not reviewed)
name: APFOne_TheSeekersFiniteRangeTheTaxicabRadiusAFieldsSumAdditiveReadingsAStepByAxisRunOnASchedulePlaceCenteredResponsesAndARateOfSpread
title: The Seeker's finite range, its definitions: the taxicab radius and distance, the sum of two fields, an additive
 integer reading, a step by axis run on a schedule, a rule's centered response at a place, and a rate of spread
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-08 12:14 Pacific: "yes, proceed as advised", to this seat's
 question whether to retype the Seeker's installed56 into the tree. A direction. The Seeker's 055 (K55Front radius55;
 K55Finite add55, many55, additive55, tower55, series55; K55Uniform diff55, plus55, dist55, entry55, coords55, adds55,
 band55; K55Transfer evolve55, rate55) and 056 (L56Run cen56, repeats56), packages a178a6b6… and 56c607ee…, built at
 this seat and matched. Carried in tree form. Changes: the sum of two fields uses the tree's add4 (row 485) in place of
 nadd, which is the same sum; nought is written out in place of blank43; and the run on a schedule takes the schedule
 as an argument, where his evolve55 used his axis42 schedule, so that the rate is said for every schedule.
status: SUPPLIED definitions: plain arithmetic of the grid and of maps of fields. No choice of the world is made here.
statement: definitions only, and no claim.
 1. radius p, diff p q, plus p q, dist p q: the taxicab size of a place, the difference and sum of places, the taxicab
    distance.
 2. addF f g: two fields added place by place. many n v: v added to itself n times.
 3. additive h: an integer reading of fields that adds.
 4. tower, series: the nested sums used in the proof of finiteRange.
 5. entry i v: the i-th part of a number.
 6. coords D k p F: the rule along axis k read at p, on the field set with p as its origin. adds D: the rule adds on
    whole fields. band D R: the rule at a place reads only places at distance R or less.
 7. evolve D σ F n: n steps of the rule, the axis of each taken from the schedule σ.
 8. rate D R: after n steps, on any schedule, a place reads only places at distance R times n or less.
 9. cen D p F: the rule's response at p to a field set with p as its origin. repeats D: finitely many such responses.
note: Beside the chain. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or
 that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFOne_SibsCarryingReadAsTwoComplexNumbersAddingAndReversingANumberTheComplexDeterminantOfTwoPairsAndAPairTimesAComplexNumber
import Definitions.Def_APFPaper6_MarksOnTheGrid

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid
open APFOne.SibsCarryingByComplexMultiples (add4)

namespace APFOne.SeekersFiniteRange

/-- 1. The taxicab size of a place. -/
def radius (p : V3) : ℤ := |p.x| + |p.y| + |p.z|
def diff (p q : V3) : V3 := ⟨p.x - q.x, p.y - q.y, p.z - q.z⟩
def plus (p q : V3) : V3 := ⟨p.x + q.x, p.y + q.y, p.z + q.z⟩
def dist (p q : V3) : ℤ := radius (diff p q)

/-- 2. Two fields added place by place, and a number added to itself `n` times. -/
def addF (f g : V3 → Num4) : V3 → Num4 := fun p => add4 (f p) (g p)
def many : ℕ → Num4 → Num4
  | 0, _ => ⟨0, 0, 0, 0⟩
  | n + 1, v => add4 v (many n v)

/-- 3. An integer reading of fields that adds. -/
def additive (h : (V3 → Num4) → ℤ) : Prop := ∀ f g, h (addF f g) = h f + h g

/-- 4. The nested sums of the proof. -/
def tower (u : ℕ → V3 → Num4) (c : ℕ → ℕ) (p : V3) : ℕ → ℕ → Num4
  | 0, _ => ⟨0, 0, 0, 0⟩
  | d + 1, n => add4 (u n p) (many (c n) (tower u c p d (n + 1)))
def series (w : V3 → ℕ) (u : ℕ → V3 → Num4) (c : ℕ → ℕ) (n : ℕ) : V3 → Num4 :=
  fun p => tower u c p (w p) n

/-- 5. The parts of a number. -/
def entry (i : Fin 4) (v : Num4) : ℤ :=
  if i = 0 then v.r else if i = 1 then v.x else if i = 2 then v.y else v.z

/-- 6. A rule by axis, read at a place on the field set with that place as origin; that it adds; that it has a band. -/
def coords (D : Fin 3 → (V3 → Num4) → V3 → Num4) (k : Fin 3) (p : V3) (F : V3 → Num4) : Num4 :=
  D k (fun q => F (diff q p)) p
def adds (D : Fin 3 → (V3 → Num4) → V3 → Num4) : Prop :=
  ∀ k F G, D k (addF F G) = addF (D k F) (D k G)
def band (D : Fin 3 → (V3 → Num4) → V3 → Num4) (R : ℕ) : Prop :=
  ∀ k p (F G : V3 → Num4), (∀ q, dist q p ≤ (R : ℤ) → F q = G q) → D k F p = D k G p

/-- 7. `n` steps of the rule on a schedule of axes. -/
def evolve (D : Fin 3 → (V3 → Num4) → V3 → Num4) (σ : ℕ → Fin 3) (F : V3 → Num4) : ℕ → V3 → Num4
  | 0 => F
  | n + 1 => D (σ n) (evolve D σ F n)

/-- 8. A rate of spread, on every schedule. -/
def rate (D : Fin 3 → (V3 → Num4) → V3 → Num4) (R : ℕ) : Prop :=
  ∀ (σ : ℕ → Fin 3) (F G : V3 → Num4) (n : ℕ) (p : V3),
    (∀ q, dist q p ≤ (R : ℤ) * n → F q = G q) → evolve D σ F n p = evolve D σ G n p

/-- 9. A rule's centered responses, and finitely many of them. -/
def cen (D : (V3 → Num4) → V3 → Num4) (p : V3) (F : V3 → Num4) : Num4 := D (fun x => F (diff x p)) p
def repeats (D : (V3 → Num4) → V3 → Num4) : Prop := (Set.range (cen D)).Finite

end APFOne.SeekersFiniteRange
