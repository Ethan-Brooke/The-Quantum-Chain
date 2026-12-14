/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_the_hole_statements_for_strip_homogeneity
title: Hole in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, Hole159.lean and its original source and build records.
statement: Original service and the 148 positive detector coexist with a hole beyond any prescribed ceiling. The complete suffix is charged against all spent addresses.
-/
import Definitions.Def_APFSeeker_TheHoleForStripHomogeneity

set_option autoImplicit false

namespace Seeker.Hole159

open APFOne APFOne.Quarter APFOne.TilingUnderH APFOne.TubesInSpace

open APFPaper6.TurnRule3 (V3)

open APFPaper1.Continuation Seeker.Incidence139 Seeker.Receiver148

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served)

open Seeker.Patterns139 (links)

/-- Every raw link agrees, including links in the chosen native frame. Equality covers
the entire half-space, all axes and heights, not merely individual plaquette values. -/
theorem sameLinks (R : ℕ) (axis : Fin 3) (p : V3) (hp : p.y ≤ (R : ℤ)) :
    links (pattern R) axis p = links (Geometry142.pattern false) axis p := by
  have h : p.y ≠ row R := by unfold row; omega
  simp [Patterns139.links, pattern, h]

theorem sameFlux (R : ℕ) (axis : Fin 3) (p : Place) (hp : p.2.1 ≤ (R : ℤ)) :
    squareFlux (links (pattern R)) axis p =
      squareFlux (links (Geometry142.pattern false)) axis p := by
  have h : p.2.1 ≠ row R := by unfold row; omega
  simp [Patterns139.prescribed, pattern, h]

/-- A vertex of the missing square has no incident turned square of any orientation. -/
theorem hole (R : ℕ) (z : ℤ) :
    ¬ ∃ axis s, squareFlux (links (pattern R)) axis s ≠ 0 ∧
      corner3 (0,row R,z) axis s := by
  rintro ⟨axis,⟨x,y,h⟩,hot,incident⟩
  by_cases hor : axis = 2
  · subst axis
    have good : pattern R x y ≠ 0 := by simpa [Patterns139.prescribed] using hot
    have hc : corner (0,row R) (x,y) := incident.2
    change (0-x=0 ∨ 0-x=1) ∧ (row R-y=0 ∨ row R-y=1) at hc
    by_cases removed : x = 0 ∧ y = row R
    · exact good (by simp [pattern,removed])
    · have active : Geometry142.pattern false x y ≠ 0 := by simpa [pattern,removed] using good
      have pairs : y % 2 = 0 ∧ x % 2 = 0 := by
        by_contra bad
        apply active
        unfold Geometry142.pattern
        rw [if_neg]
        simpa only [Bool.false_eq_true, if_false, sub_zero] using bad
      unfold row at hc removed
      omega
  · apply hot
    simp [Patterns139.prescribed,hor]

/-- The very same two-face guard as the aligned 148 detector. -/
theorem detector (R : ℕ) : Rect616.vertical (links (pattern R)) 2 0 0 = 1 := by
  have nz : (0 : ℤ) ≠ row R := by unfold row; omega
  rw [Rect616.verticalSum]
  norm_num [Rect616.xy,Patterns139.prescribed,pattern,Geometry142.pattern,nz]

/-- Even the complete raw half-space data and a guaranteed positive named guard
cannot decide global incidence on the class of supplied planar link tables. -/
theorem noCoverageDecision (R : ℕ) :
    ¬ ∃ D : (Fin 3 → {p : V3 // p.y ≤ (R : ℤ)} → ZMod 4) → Prop,
      ∀ A : ℤ → ℤ → ZMod 4, Rect616.vertical (links A) 2 0 0 = 1 →
        (D (fun axis p => links A axis p.1) ↔
          ∀ v : Place, ∃ n s, squareFlux (links A) n s ≠ 0 ∧ corner3 v n s) := by
  rintro ⟨D,law⟩
  have alignedHit : Rect616.vertical (links (Geometry142.pattern false)) 2 0 0 = 1 := by
    rw [Rect616.verticalSum]
    decide +kernel
  have hk := Models142.spatialK (Geometry142.pattern false) (Geometry142.top false).1
  have aligned := (law _ alignedHit).mpr (fun v => by
    obtain ⟨⟨axis,s⟩,hs,_⟩ := hk v
    exact ⟨axis,s,hs⟩)
  have agreement :
      (fun axis (p : {p : V3 // p.y ≤ (R : ℤ)}) => links (pattern R) axis p.1) =
      (fun axis (p : {p : V3 // p.y ≤ (R : ℤ)}) => links (Geometry142.pattern false) axis p.1) := by
    funext axis p
    exact sameLinks R axis p.1 p.property
  rw [← agreement] at aligned
  exact hole R 0 ((law _ (detector R)).mp aligned (0,row R,0))

/-- Original service and the 148 positive detector coexist with a hole beyond any
prescribed ceiling. The complete suffix is charged against all spent addresses. -/
theorem named (R : ℕ) (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (k : Fin 2) :
    let L := links (pattern R)
    let x := liftRoom L (start site b Pair083.named83)
    let z := liftRoom L (served k)
    let w := full k
    closure (squareFlux L) ∧
    (∀ h : ℤ, ¬ ∃ n s, squareFlux L n s ≠ 0 ∧ corner3 (0,row R,h) n s) ∧
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (Knock132.wholeWord k) x z ∧ InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    Executes stepQO w x (finish z) ∧ (InClassQO C gTwo x ⟨gTwo,w⟩ ↔ 5 ≤ cap C gTwo) ∧
    Return.satisfies C hr ((finish z).1.1,(finish z).2) ∧
    (finish z).1.1.1 pickupKey = true ∧ (finish z).1.1.1 detectorKey = true ∧
    OccupiedFlight.charge w = paid ∧ (∀ ε : NNReal, Price086.bill86 ε w = 5*ε) ∧
    ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,w.append u⟩ ↔
      (∃ t, Executes stepQO u (finish z) t) ∧ calibration gTwo (paid ∪ OccupiedFlight.charge u) ≤ cap C gTwo := by
  intro L x z w
  have hit : Rect616.vertical L 2 0 0 ≠ 0 := by rw [show Rect616.vertical L 2 0 0 = 1 from detector R]; decide
  obtain ⟨original,service,originalAdm,_,_,_,runs,spent,bill,adm,terminal⟩ :=
    Trial148.named C hc hr b k (pattern R)
  obtain ⟨task,pick,bit,future⟩ := terminal hit
  exact ⟨Patterns139.closed _,hole R,original,service,originalAdm,(runs _).mpr ⟨hit,rfl⟩,
    adm.trans (and_iff_right hit),task,pick,bit,spent,bill,future⟩

end Seeker.Hole159
