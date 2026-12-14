/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 147
name: APFSeeker_the_strip_read_statements_for_horizontal_strip_reading
title: Strip read in the horizontal strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 147, StripRead147.lean and its original source and build records.
statement: Every offset passes the one installed edge acquisition under its actual cap.
-/
import Definitions.Def_APFSeeker_TheStripReadForHorizontalStripReading

set_option autoImplicit false

namespace Seeker.StripRead147

open APFOne APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open Seeker.Incidence139 Seeker.Rect616

open APFPaper1.Continuation Seeker.PlanarTrial142

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served)

open Seeker.Pair083 (named83)

theorem membership (d : ℤ → ℤ) (x y z : ℤ) :
    (x,y) ∈ planeTurns (Patterns139.links (pattern d)) z ↔
      x % 2 = 0 ∧ (y - d x) % 2 = 0 := by
  change squareFlux _ 2 (x,y,z) ≠ 0 ↔ _
  rw [Patterns139.prescribed]
  change (if x % 2 = 0 ∧ (y - d x) % 2 = 0 then (1 : ZMod 4) else 0) ≠ 0 ↔ _
  by_cases h : x % 2 = 0 ∧ (y - d x) % 2 = 0
  · rw [if_pos h]
    exact iff_of_true (by decide) h
  · rw [if_neg h]
    exact iff_of_false (fun ne => ne rfl) h

theorem covered (d : ℤ → ℤ) (z : ℤ) : K (planeTurns (Patterns139.links (pattern d)) z) := by
  rintro ⟨x,y⟩
  let a := x - x % 2
  let b := y - (y-d a) % 2
  refine ⟨(a,b), ⟨(membership d a b z).mpr ?_, ?_⟩, ?_⟩
  · dsimp only [b,a]; omega
  · change (x-a=0 ∨ x-a=1) ∧ (y-b=0 ∨ y-b=1)
    dsimp only [a,b]; omega
  · rintro ⟨i,j⟩ ⟨mem,atVertex⟩
    obtain ⟨hi,hj⟩ := (membership d i j z).mp mem
    change (x-i=0 ∨ x-i=1) ∧ (y-j=0 ∨ y-j=1) at atVertex
    have eq : i = a := by dsimp [a]; omega
    subst i
    have ej : j = b := by dsimp [b]; omega
    rw [ej]

private theorem consecutive (d : ℤ → ℤ) (x y : ℤ) :
    pattern d x y + pattern d x (y-1) = if x % 2 = 0 then 1 else 0 := by
  by_cases even : x % 2 = 0
  · by_cases first : (y-d x)%2=0
    · have prev : (y-1-d x)%2 ≠ 0 := by omega
      simp [pattern,even,first,prev]
    · have prev : (y-1-d x)%2 = 0 := by omega
      simp [pattern,even,first,prev]
  · simp [pattern,even]

/-- Exact signed flux on every horizontal-edge rectangle, at every height. -/
theorem everyHorizontal (d : ℤ → ℤ) (x y z : ℤ) :
    horizontal (Patterns139.links (pattern d)) x y z = if x % 2 = 0 then 1 else 0 := by
  rw [horizontalSum]
  simpa only [xy, Patterns139.prescribed, eq_self, if_true] using consecutive d x y

theorem verticalControl :
    vertical (Patterns139.links (pattern (fun _ => 0))) 2 0 0 = 1 ∧
    vertical (Patterns139.links (pattern oneShift)) 2 0 0 = 0 ∧
    ¬ Flank142.alike (planeTurns (Patterns139.links (pattern oneShift)) 0) := by
  refine ⟨?_,?_,?_⟩
  · rw [verticalSum]; norm_num [xy,Patterns139.prescribed,pattern]
  · rw [verticalSum]; norm_num [xy,Patterns139.prescribed,pattern,oneShift]
  · intro flank
    have mid : ((1,0) : ℤ × ℤ) ∉ planeTurns (Patterns139.links (pattern oneShift)) 0 := by
      rw [membership]; decide
    have left := (membership oneShift 0 0 0).mpr (by decide)
    have right : ((2,0) : ℤ × ℤ) ∉ planeTurns (Patterns139.links (pattern oneShift)) 0 := by
      rw [membership]; decide
    exact right ((flank 1 0 mid).2.mp left)

/-- Even the entire signed horizontal-edge table, supplied simultaneously as
mathematical data, cannot decide the flank law on these fully covered fields. -/
theorem noHorizontalDecision :
    ¬ ∃ D : (ℤ → ℤ → ℤ → ZMod 4) → Prop, ∀ d : ℤ → ℤ,
      D (horizontal (Patterns139.links (pattern d))) ↔
        Flank142.alike (planeTurns (Patterns139.links (pattern d)) 0) := by
  rintro ⟨D, law⟩
  let straight : ℤ → ℤ := fun _ => 0
  have shape : planeTurns (Patterns139.links (pattern straight)) 0 = tubeArray (0,0) := by
    ext ⟨x,y⟩
    rw [membership]
    simp [tubeArray, straight]
  have aligned := (Flank142.tube _ (covered straight 0)).mp ⟨(0,0),shape⟩
  have sameTable : horizontal (Patterns139.links (pattern straight)) =
      horizontal (Patterns139.links (pattern oneShift)) := by
    funext x y z
    rw [everyHorizontal, everyHorizontal]
  have yes := (law straight).mpr aligned
  rw [sameTable] at yes
  exact verticalControl.2.2 ((law oneShift).mp yes)

/-- Every offset passes the one installed edge acquisition under its actual cap. -/
theorem receiver (d : ℤ → ℤ) (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (k : Fin 2) :
    let L := Patterns139.links (pattern d)
    let x := liftRoom L (start site b named83)
    let z := liftRoom L (served k)
    let y := terminal z
    let w := full k
    K3 (squareFlux L) ∧ closure (squareFlux L) ∧
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (Knock132.wholeWord k) x z ∧ InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    Executes stepQO w x y ∧ (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ 5 ≤ cap C gTwo) ∧
    Return.satisfies C hr (y.1.1,y.2) ∧ y.1.1.1 pickKey = true ∧ y.1.1.1 catchKey = true ∧
    OccupiedFlight.charge w = paid ∧ (∀ ε : NNReal, Price086.bill86 ε w = 5*ε) ∧
    ∀ {h : Ctx} (v : Word Fr gTwo h), InClassQO C gTwo x ⟨h,w.append v⟩ ↔
      (∃ t, Executes stepQO v y t) ∧ calibration gTwo (paid ∪ OccupiedFlight.charge v) ≤ cap C gTwo := by
  intro L x z y w
  obtain ⟨original,service,oldAdmission,_,_,_,run,spent,bill,adm,finish⟩ :=
    PlanarTrial142.named C hc hr b k (pattern d)
  have positive : pattern d 0 2 + pattern d 0 1 ≠ 0 := by
    have eq := consecutive d 0 2
    change pattern d 0 2 + pattern d 0 1 = 1 at eq
    rw [eq]; decide
  obtain ⟨task,pick,catchBit,future⟩ := finish positive
  exact ⟨Models142.spatialK _ (covered d 0),Patterns139.closed _,original,service,oldAdmission,
    (run y).mpr ⟨positive,rfl⟩,adm.trans (and_iff_right positive),
    task,pick,catchBit,spent,bill,future⟩

end Seeker.StripRead147
