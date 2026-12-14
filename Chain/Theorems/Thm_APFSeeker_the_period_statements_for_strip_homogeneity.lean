/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 159
name: APFSeeker_the_period_statements_for_strip_homogeneity
title: Period in the strip homogeneity
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 159, Period159.lean and its original source and build records.
statement: The original trial separately pays for execution and readback at the fifth distinct receiver address. The turn pattern was supplied before this trial.
-/
import Definitions.Def_APFSeeker_ThePeriodForStripHomogeneity

set_option autoImplicit false

namespace Seeker.Period159

open APFOccupant.LeastPrice APFOne.TilingUnderH

open Seeker.StripRead147 Seeker.Rect616 Seeker.Patterns139

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge)

open Seeker.TrialField140 (liftRoom)

open Seeker.Trial142 (served)

open Seeker.Receiver148

theorem repeating (x y z : ℤ) :
    ((x+4,y) ∈ initial z ↔ (x,y) ∈ initial z) ∧
    ((x,y+2) ∈ initial z ↔ (x,y) ∈ initial z) := by
  simp only [initial,membership,offset]
  have h : (x+4)%4 = x%4 := by omega
  rw [h]
  split <;> omega

/-- Coordinates in the fundamental cell are read from the literal initial link table. -/
theorem cellReads (x : Fin 4) (y : Fin 2) (z : ℤ) :
    (x,y) ∈ turned ↔ ((x.val : ℤ),(y.val : ℤ)) ∈ initial z := by
  rw [show ((x.val : ℤ),(y.val : ℤ)) ∈ initial z ↔ _ from membership offset _ _ z]
  exact (show ∀ (a : Fin 4) (b : Fin 2), (a,b) ∈ turned ↔
    (a.val : ℤ)%2 = 0 ∧ ((b.val : ℤ) - offset a.val)%2 = 0 by decide) x y

/-- World price in one planar 4 by 2 period. Competitors include every subset
    of the eight planar squares whose corners cover the entire period. -/
theorem least (ε : ℕ) (hε : 0 < ε) (competitor : Finset Cell)
    (seen : EveryPlaceSees sites competitor) :
    price ε turned = 2*ε ∧ price ε turned ≤ price ε competitor ∧
    (price ε competitor = price ε turned ↔ OneAtEveryPlace sites competitor) := by
  constructor
  · rw [price,show turned.card = 2 by decide,Nat.mul_comm]
  · exact A2s_least_price_is_met_just_where_every_place_has_one_turned_square
      ε hε sites (by decide) competitor turned seen (by unfold OneAtEveryPlace; decide)

/-- Match all 48 face labels, including both perpendicular orientations, to
    the actual field on integer representatives of the spatial period. -/
theorem cellReads3 (n : Fin 3) (x : Fin 4) (y z : Fin 2) :
    (n,x,y,z) ∈ turned3 ↔
      Incidence139.squareFlux (links (pattern offset)) n ((x.val : ℤ),(y.val : ℤ),(z.val : ℤ)) ≠ 0 := by
  rw [prescribed]
  exact (show ∀ (i : Fin 3) (a : Fin 4) (b c : Fin 2), (i,a,b,c) ∈ turned3 ↔
      (if i = 2 then pattern offset (a.val : ℤ) (b.val : ℤ) else 0) ≠ 0 by decide) n x y z

/-- The comparison has no restriction on competitor orientation or closure.
    It prices turned faces in the period using pass 608's natural price unit. -/
theorem least3 (ε : ℕ) (hε : 0 < ε) (competitor : Finset Face3)
    (seen : EveryPlaceSees sites3 competitor) :
    price ε turned3 = 4*ε ∧ price ε turned3 ≤ price ε competitor ∧
    (price ε competitor = price ε turned3 ↔ OneAtEveryPlace sites3 competitor) := by
  constructor
  · rw [price,show turned3.card = 4 by decide,Nat.mul_comm]
  · exact A2s_least_price_is_met_just_where_every_place_has_one_turned_square
      ε hε sites3 (by decide) competitor turned3 seen (by unfold OneAtEveryPlace; decide)

theorem geometry : K (initial 0) ∧ ¬ Flank142.alike (initial 0) ∧
    vertical (links (pattern offset)) 2 0 0 = 1 := by
  refine ⟨covered offset 0, ?_, ?_⟩
  · intro flanks
    have blank : (3,0) ∉ initial 0 := by rw [initial,membership]; decide
    have left : (2,0) ∈ initial 0 := (membership offset 2 0 0).2 (by decide)
    have right : (4,0) ∉ initial 0 := by rw [initial,membership]; decide
    exact right ((flanks 3 0 blank).2.mp left)
  · rw [StripControl148.parity]; decide

theorem spatial :
    APFOne.TubesInSpace.K3 (Incidence139.squareFlux (links (pattern offset))) ∧
    APFOne.TubesInSpace.closure (Incidence139.squareFlux (links (pattern offset))) :=
  ⟨Models142.spatialK _ geometry.1, closed _⟩

/-- The original trial separately pays for execution and readback at the fifth
    distinct receiver address. The turn pattern was supplied before this trial. -/
theorem service (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (budget : 5 ≤ cap C gTwo)
    (b : Bool) (k : Fin 2) :
    let L := links (pattern offset)
    let x := liftRoom L (start site b Pair083.named83)
    let z := liftRoom L (served k)
    HeldGrid138.OriginalRun C hr b k ∧
    Executes stepQO (Knock132.wholeWord k) x z ∧ InClassQO C gTwo x ⟨gTwo,Knock132.wholeWord k⟩ ∧
    Executes stepQO (full k) x (finish z) ∧ InClassQO C gTwo x ⟨gTwo,full k⟩ ∧
    Return.satisfies C hr ((finish z).1.1,(finish z).2) ∧ (finish z).1.1.1 detectorKey = true ∧
    (∀ ε : NNReal, Price086.bill86 ε (full k) = 5*ε) ∧
    ∀ {h : Ctx} (u : Word Fr gTwo h), InClassQO C gTwo x ⟨h,(full k).append u⟩ ↔
      (∃ t, Executes stepQO u (finish z) t) ∧ calibration gTwo (paid ∪ charge u) ≤ cap C gTwo := by
  intro L x z
  obtain ⟨orig,serviceRun,serviceAdm,_,_,_,run,_,bill,adm,finishData⟩ :=
    Trial148.named C hc hr b k (pattern offset)
  have active : vertical L 2 0 0 ≠ 0 := by rw [show vertical L 2 0 0 = 1 from geometry.2.2]; decide
  obtain ⟨task,_,det,future⟩ := finishData active
  exact ⟨orig,serviceRun,serviceAdm,(run _).2 ⟨active,rfl⟩,adm.2 ⟨active,budget⟩,task,det,bill,@future⟩

end Seeker.Period159
