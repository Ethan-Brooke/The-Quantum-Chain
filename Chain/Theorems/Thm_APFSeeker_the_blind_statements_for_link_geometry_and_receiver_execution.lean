/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_the_blind_statements_for_link_geometry_and_receiver_execution
title: Blind in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Blind142.lean and its original source and build records.
statement: No function of all paid, original-room observations in this sublanguage recovers the fixed top-edge reading over the closed K geometries.
-/
import Definitions.Def_APFSeeker_TheBlindForLinkGeometryAndReceiverExecution

set_option autoImplicit false

namespace Seeker.Blind142

open APFOne APFOne.Quarter APFPaper1.Continuation

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open APFOne.TubesInSpace (closure)

open APFOne.TilingUnderH (K)

open APFOccupant.LocalHalfTurn (SameLoop)

open Seeker.TrialField140 (liftRoom noFirst setFirst)

open Seeker.ServedGeometry140 (room)

open Seeker.Pair083 (named83)

open Seeker.Domain089 (afterService89)

open Seeker.LocalLoop141 (serves reachedTurns)

open Seeker.Incidence139 (squareFlux)

/-- Exact native execution observed on the entire original room. Both directions
use the same typed word; its first-way link table is the only varying input. -/
theorem projectedRun {g h : Ctx} (v : Word Fr g h) (quiet : noFirst v = true)
    (x : St g) (y : St h) (L : LinksQ) :
    (∃ t, Executes stepQO v (liftRoom L x) t ∧ room t = y) ↔ Executes step v x y := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    have reset := TrialField140.runSet v quiet (fun _ _ => 0) ht
    change Executes stepQO v (evenQO x) (setFirst (fun _ _ => 0) t) at reset
    obtain ⟨u,eh,hu⟩ :=
      (at_even_links_a_word_of_the_quarter_turn_one_world_runs_as_in_the_one_world v x _).mp reset
    have eq := congrArg room eh
    change room t = u at eq
    exact eq.symm ▸ hu
  · intro hu
    exact ⟨liftRoom L y,TrialField140.liftRun v quiet L hu,rfl⟩

/-- Complete characterization, including failed execution and over-budget words. -/
theorem paidIff (C : NNReal) (b : Bool) (k : Fin 2) (L : LinksQ)
    (service : serves C b k L) {h : Ctx} (v : Word Fr gTwo h) (y : St h) :
    paidProfile C b k L h v y ↔ noFirst v = true ∧
      Executes step v (Knock132.after k (afterService89 named83)) y ∧
      calibration gTwo (Dispatch.keys ∪ OccupiedFlight.charge v) ≤ cap C gTwo := by
  obtain ⟨_,_,future⟩ := service
  constructor
  · rintro ⟨hq,had,ht⟩
    exact ⟨hq,(projectedRun v hq _ _ L).mp ht,((future v).mp had).2⟩
  · rintro ⟨hq,run,budget⟩
    obtain ⟨t,ht,eq⟩ := (projectedRun v hq _ _ L).mpr run
    exact ⟨hq,(future v).mpr ⟨⟨t,ht⟩,budget⟩,t,ht,eq⟩

/-- No function of all paid, original-room observations in this sublanguage
recovers the fixed top-edge reading over the closed K geometries. -/
theorem noProfileDecoder (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (b : Bool) (k : Fin 2) :
    let z := Knock132.after k (afterService89 named83)
    HeldGrid138.OriginalRun C hr b k ∧
    ¬ ∃ d : PaidProfile → Prop, ∀ L : LinksQ,
      closure (squareFlux L) → serves C b k L → K (reachedTurns (liftRoom L z)) →
      (d (paidProfile C b k L) ↔ SameLoop (reachedTurns (liftRoom L z)) (1,2) (0,2)) := by
  intro z
  obtain ⟨service,Lt,Ls,ct,cs,st,ss,_,_,_,_,kt,ks,_,_,yes,no⟩ :=
    LocalLoop141.named C hc hr b k
  refine ⟨service,?_⟩
  rintro ⟨d,reads⟩
  have same : paidProfile C b k Lt = paidProfile C b k Ls := by
    funext h v y
    exact propext ((paidIff C b k Lt st v y).trans (paidIff C b k Ls ss v y).symm)
  have answer := (reads Lt ct st kt).2 yes
  rw [same] at answer
  exact no ((reads Ls cs ss ks).1 answer)

end Seeker.Blind142
