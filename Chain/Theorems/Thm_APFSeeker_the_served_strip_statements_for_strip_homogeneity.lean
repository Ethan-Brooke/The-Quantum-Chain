/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_the_served_strip_statements_for_strip_homogeneity
title: Served strip in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, ServedStrip159.lean and its original source and build records.
statement: A single source table, chosen before either starting side and ring, agrees with the aligned links throughout the requested region. On that same source the original service and the positive detector word run and the opposite-flank law fails.
-/
import Theorems.Thm_APFSeeker_the_starting_strip_statements_for_strip_homogeneity

set_option autoImplicit false

namespace Seeker.ServedStrip159

open APFOne APFOne.Quarter APFOne.TubesInSpace APFPaper1.Continuation

open APFOne.OccupiedFlight (charge)

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served)

open Seeker.StripRead147 (pattern)

open Seeker.Patterns139 (links)

open Seeker.Incidence139 Seeker.Rect616 Seeker.StartingStrip159 Seeker.Receiver148

/-- A single source table, chosen before either starting side and ring, agrees with
the aligned links throughout the requested region. On that same source the original
service and the positive detector word run and the opposite-flank law fails. -/
theorem named (right : ℤ) :
    ∃ s : ℤ, right < s ∧
      (∀ k p, p.x ≤ right → links (pattern (shiftAt s)) k p = links (pattern aligned) k p) ∧
      horizontal (links (pattern (shiftAt s))) = horizontal (links (pattern aligned)) ∧
      K3 (squareFlux (links (pattern (shiftAt s)))) ∧ closure (squareFlux (links (pattern (shiftAt s)))) ∧
      (∀ z, ¬ Flank142.alike (planeTurns (links (pattern (shiftAt s))) z)) ∧
      ∀ (C : NNReal) (_hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2),
        let L := links (pattern (shiftAt s))
        let x := liftRoom L (start site b Pair083.named83)
        let z := liftRoom L (served k)
        HeldGrid138.OriginalRun C hr b k ∧
        Executes stepQO (Knock132.wholeWord k) x z ∧ InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
        Executes stepQO (full k) x (finish z) ∧
        (InClassQO C gTwo x ⟨gTwo,full k⟩ ↔ 5 ≤ cap C gTwo) ∧
        Return.satisfies C hr ((finish z).1.1,(finish z).2) ∧
        (finish z).1.1.1 detectorKey = true ∧ charge (full k) = paid ∧
        (∀ ε : NNReal, Price086.bill86 ε (full k) = 5*ε) ∧
        ∀ {h : Ctx} (v : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(full k).append v⟩ ↔
          (∃ t, Executes stepQO v (finish z) t) ∧ calibration gTwo (paid ∪ charge v) ≤ cap C gTwo := by
  obtain ⟨s, bound, hi, before, table, cover, closed, fails⟩ := pastEveryBound right
  refine ⟨s, bound, before, table, cover, closed, fails, ?_⟩
  intro C hc hr b k L x z
  have active : vertical L 2 0 0 ≠ 0 := by
    change vertical (links (pattern (shiftAt s))) 2 0 0 ≠ 0
    rw [StripControl148.parity]
    have other : 2 ≠ s := by omega
    simp [shiftAt,other]
    decide
  obtain ⟨original, service, admitService, _, _, _, run, spent, bill, admission, finishData⟩ :=
    Trial148.named C hc hr b k (pattern (shiftAt s))
  obtain ⟨task, _, bit, future⟩ := finishData active
  exact ⟨original, service, admitService, (run _).2 ⟨active,rfl⟩,
    admission.trans (and_iff_right active), task, bit, spent, bill, future⟩

end Seeker.ServedStrip159
