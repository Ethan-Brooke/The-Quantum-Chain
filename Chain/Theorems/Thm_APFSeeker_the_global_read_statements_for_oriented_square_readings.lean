/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 143
name: APFSeeker_the_global_read_statements_for_oriented_square_readings
title: Global read in the oriented square readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 143, GlobalRead143.lean and its original source and build records.
statement: The original data and complete books and marks produced by the two tested experiments also fail to select the absolute hand on this homogeneous pair.
-/
import Definitions.Def_APFSeeker_TheGlobalReadForOrientedSquareReadings

set_option autoImplicit false

namespace Seeker.GlobalRead143

open APFOne APFOne.Quarter APFPaper1.Continuation APFOne.TubesInSpace

open APFOne.OccupiedFlight (charge)

open Seeker.Trial143 (launch serviceEnd entries)

open Seeker.Trial142 (served)

open PlanarTrial142 (pickKey)

/-- The successful lower-side reading survives global reversal, including on
the signed-homogeneous sector. The absolute square signs remain opposite. -/
theorem uniformTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (budget : 5 ≤ cap C gTwo)
    (b neg : Bool) (k : Fin 2) :
    let L := Global143.links neg
    let x := launch L b
    let w := Word143.full k false
    let y := Word143.terminal (serviceEnd L k) false
    H3 (Incidence139.squareFlux L) ∧ K3 (Incidence139.squareFlux L) ∧
    Incidence139.squareFlux L 2 (0,2,3) = Square143.sign neg ∧
    HeldGrid138.OriginalRun C hr b k ∧ Executes stepQO w x y ∧ InClassQO C gTwo x ⟨gTwo,w⟩ ∧
    (∀ ε : NNReal, Price086.bill86 ε w = 5*ε) ∧ Return.satisfies C hr (y.1.1,y.2) ∧
    y.1.1.1 pickKey = true ∧ y.1.1.1 (Word143.key false) = true ∧
    ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,w.append u⟩ ↔
      (∃ z, Executes stepQO u y z) ∧ calibration gTwo (Word143.paid false ∪ charge u) ≤ cap C gTwo := by
  intro L x w y
  obtain ⟨orig,_,_,_,_,_,_,_,run,_,bill,ad,last⟩ := Receiver143.named C hc hr b k
    (Global143.pattern neg) neg neg false (Tube143.uniform neg)
  have side : false = (neg ^^ neg) := by cases neg <;> rfl
  obtain ⟨task,pick,rec,future⟩ := last side
  have count := (Global143.named C hc hr budget b neg k).2.1
  exact ⟨(Global143.geometry neg).1,(Global143.geometry neg).2.1,count,orig,
    (run y).mpr ⟨side,rfl⟩,ad.mpr ⟨side,budget⟩,bill,task,pick,rec,future⟩

/-- On the existing checkerboard link field and its global reversal the
upper-side offer is the executable one. The earlier lower-side uniform trial
and this upper-side trial are two independently specified continuations. -/
theorem checkerTrial (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (budget : 5 ≤ cap C gTwo)
    (b rev : Bool) (k : Fin 2) :
    let L := Patterns139.links (Tube143.pattern rev)
    let x := launch L b
    let w := Word143.full k true
    let y := Word143.terminal (serviceEnd L k) true
    HeldGrid138.OriginalRun C hr b k ∧ Executes stepQO w x y ∧ InClassQO C gTwo x ⟨gTwo,w⟩ ∧
    (∀ ε : NNReal, Price086.bill86 ε w = 5*ε) ∧ Return.satisfies C hr (y.1.1,y.2) ∧
    y.1.1.1 pickKey = true ∧ y.1.1.1 (Word143.key true) = true ∧
    ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,w.append u⟩ ↔
      (∃ z, Executes stepQO u y z) ∧ calibration gTwo (Word143.paid true ∪ charge u) ≤ cap C gTwo := by
  intro L x w y
  obtain ⟨orig,_,_,_,_,_,_,_,run,_,bill,ad,last⟩ := Receiver143.named C hc hr b k
    (Tube143.pattern rev) (!rev) rev true (Tube143.checker rev)
  have side : true = ((!rev) ^^ rev) := by cases rev <;> rfl
  obtain ⟨task,pick,rec,future⟩ := last side
  exact ⟨orig,(run y).mpr ⟨side,rfl⟩,ad.mpr ⟨side,budget⟩,bill,task,pick,rec,future⟩

/-- The original data and complete books and marks produced by the two tested
experiments also fail to select the absolute hand on this homogeneous pair. -/
theorem noAbsolute (b : Bool) (k : Fin 2) :
    ¬ ∃ read : _ → ZMod 4, ∀ neg, read (readings b k neg) = Square143.sign neg := by
  rintro ⟨read,agreement⟩
  have same : readings b k false = readings b k true := by
    unfold readings
    apply Prod.ext
    · exact Source143.common _ _ _ _
    · change entries (Word143.terminal (serviceEnd (Global143.links false) k) false) =
        entries (Word143.terminal (serviceEnd (Global143.links true) k) false)
      unfold entries
      rw [(Word143.ledger _ _).2.1,(Word143.ledger _ _).2.2,
          (Word143.ledger _ _).2.1,(Word143.ledger _ _).2.2]
      rfl
  have e := congrArg read same
  rw [agreement false,agreement true] at e
  exact (by decide : Square143.sign false ≠ Square143.sign true) e

end Seeker.GlobalRead143
