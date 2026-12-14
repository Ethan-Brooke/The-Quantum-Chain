/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_source_statements_for_oriented_square_readings
title: Source in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, Source143.lean and its original source and build records.
statement: A physical word of any length also cannot change this signed count. The unrestricted final context and external capacity do not alter this invariant.
-/
import Definitions.Def_APFSeeker_TheSourceForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.Source143

open APFOne APFOne.Quarter APFPaper1.Continuation

open Trial143 (launch serviceEnd finish entries)

open PlanarTrial142 (mid)

theorem common (L M : LinksQ) (b : Bool) (k : Fin 2) : observed L b k = observed M b k := by
  obtain ⟨a,d,m,f⟩ := Trial143.commonData L M b k
  unfold observed
  rw [a,d,m,f]

/-- Even arbitrary mathematical processing of these data cannot predict which
signed square was initially supplied in this pair of successful trials. -/
theorem noPrediction (b : Bool) (k : Fin 2) :
    ¬ ∃ read : _ → ZMod 4, ∀ neg : Bool, read (observed (Square143.links neg) b k) =
      Incidence139.squareFlux (Square143.links neg) 2 (0,2,3) := by
  rintro ⟨read,h⟩
  have d := congrArg read (common (Square143.links false) (Square143.links true) b k)
  rw [h false,h true,Square143.square,Square143.square] at d
  exact (by decide : Square143.sign false ≠ Square143.sign true) d

/-- A physical word of any length also cannot change this signed count. The
unrestricted final context and external capacity do not alter this invariant. -/
theorem persists (neg b : Bool) {h : Ctx} (w : Word Fr gTwo h) {y : StQ h}
    (run : Executes stepQO w (launch (Square143.links neg) b) y) :
    Incidence139.squareFlux y.1.2.1 2 (0,2,3) = Square143.sign neg :=
  (Trial143.sourceCount _ _ w run).trans (Square143.square neg 3)

theorem flat (b : Bool) {h : Ctx} (w : Word Fr gTwo h) {y : StQ h}
    (run : Executes stepQO w (launch (fun _ _ => 0) b) y) :
    Incidence139.squareFlux y.1.2.1 2 (0,2,3) = 0 := by
  rw [Trial143.sourceCount _ _ w run]
  decide

end Seeker.Source143
