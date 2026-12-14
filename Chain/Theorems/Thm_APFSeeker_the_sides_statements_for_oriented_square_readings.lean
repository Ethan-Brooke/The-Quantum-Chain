/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_sides_statements_for_oriented_square_readings
title: Sides in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Sides143.lean and its original source and build records.
statement: Both alternatives obey the signed space-homogeneity premise, unique incident face, cube closure, and the unturned-flank law. None of the earlier projected source readings separates them; the upper native word does at this budget.
-/
import Definitions.Def_APFSeeker_TheSidesForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.Sides143

open APFOne APFOne.Quarter APFOne.TubesInSpace

open Seeker.Incidence139 (squareFlux)

/-- At sufficient capacity, the actual five-address upper word succeeds exactly
on the checker alternative. -/
theorem upperIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (budget : 5 ≤ cap C gTwo)
    (b : Bool) (k : Fin 2) (checker rev : Bool) :
    upper C b k (table checker rev) ↔ checker = true := by
  cases checker
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,ad,_⟩ := Receiver143.named C hc hr b k
      (Global143.pattern rev) rev rev true (Tube143.uniform rev)
    change InClassQO C gTwo _ _ ↔ false = true
    apply iff_of_false _ Bool.noConfusion
    intro yes
    have side := (ad.mp yes).1
    cases rev <;> contradiction
  · obtain ⟨_,_,yes,_⟩ := GlobalRead143.checkerTrial C hc hr budget b rev k
    exact iff_of_true yes rfl

/-- Even a Prop-valued predictor of whole-word upper admission cannot factor
through the original room projections and the earlier two book/memory cuts. -/
theorem noPrediction (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (budget : 5 ≤ cap C gTwo)
    (b : Bool) (k : Fin 2) (rev : Bool) :
    ¬ ∃ read : _ → Prop, ∀ checker : Bool,
      read (Source143.observed (table checker rev) b k) ↔ upper C b k (table checker rev) := by
  rintro ⟨read,agrees⟩
  have e := congrArg read (Source143.common (table false rev) (table true rev) b k)
  have u := (agrees true).mpr ((upperIff C hc hr budget b k true rev).mpr rfl)
  exact Bool.noConfusion ((upperIff C hc hr budget b k false rev).mp ((agrees false).mp (e.mpr u)))

/-- Both alternatives obey the signed space-homogeneity premise, unique incident
face, cube closure, and the unturned-flank law. None of the earlier projected
source readings separates them; the upper native word does at this budget. -/
theorem homogeneousPair (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (budget : 5 ≤ cap C gTwo) (b : Bool) (k : Fin 2) (rev : Bool) :
    (∀ checker : Bool, let L := table checker rev
      H3 (squareFlux L) ∧ K3 (squareFlux L) ∧ closure (squareFlux L) ∧
      (∀ z : ℤ, Flank142.alike (Rect616.planeTurns L z)) ∧
      (upper C b k L ↔ checker = true)) ∧
    Source143.observed (table false rev) b k = Source143.observed (table true rev) b k ∧
    ¬ ∃ read : _ → Prop, ∀ checker : Bool,
      read (Source143.observed (table checker rev) b k) ↔ upper C b k (table checker rev) := by
  refine ⟨?_,Source143.common _ _ _ _,noPrediction C hc hr budget b k rev⟩
  intro checker
  cases checker
  · obtain ⟨h,u,c,f⟩ := Global143.geometry rev
    exact ⟨h,u,c,f,upperIff C hc hr budget b k false rev⟩
  · obtain ⟨u,c,f⟩ := Tube143.geometry rev
    exact ⟨CheckH143.both rev,u,c,fun z => (f z).2,upperIff C hc hr budget b k true rev⟩

end Seeker.Sides143
