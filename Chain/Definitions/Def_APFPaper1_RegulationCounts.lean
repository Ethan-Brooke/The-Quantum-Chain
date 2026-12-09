/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper1_RegulationCounts
title: Counts of disturbances at which each mark, or both by one response, can be saved
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
statement: eachCount and bothCount count, over a finite list of disturbances, those at which each of two marks is holdable and those at which the pair is jointly holdable. Moved out of a theorem file on 2026-11-12.
-/
import Definitions.Def_APFPaper1_Regulation
import Mathlib.Data.NNReal.Basic

set_option autoImplicit false
namespace APFPaper1.Regulation

open APFPaper1.Continuation
open Classical

universe uC uF uX uR uM
variable {Context : Type uC} {Frag : Context → Context → Type uF} {Raw : Context → Type uX}
  {R : Context → Type uR} {M : Type uM}
  (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
  (resource : (g : Context) → WordFrom Frag g → R g)
  (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
  (reads : (h : Context) → Raw h → M → Bool)

/-- Number of listed disturbances against which each mark can be saved. -/
noncomputable def eachCount (g : Context) (xs : List (Raw g)) (m1 m2 : M) : Nat :=
  xs.countP (fun x => decide (Holdable step resource calibration C reads g x m1 ∧
    Holdable step resource calibration C reads g x m2))

/-- Number of listed disturbances against which one response saves both marks. -/
noncomputable def bothCount (g : Context) (xs : List (Raw g)) (m1 m2 : M) : Nat :=
  xs.countP (fun x => decide (JointlyHoldable step resource calibration C reads g x m1 m2))

end APFPaper1.Regulation
