/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_no_nonzero_world_multiplier_survives_at_the_served_preparations
title: The site witness defeats any frame action that could preserve the placed amplitude up to a nonzero multiple
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: The site witness defeats any frame action that could preserve the placed amplitude up to a nonzero multiple. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheRealBilinearReadingOfTwoPlacedFramesOnTheOriginalField
import Theorems.Thm_APFSeeker_the_original_field_at_both_service_entries_has_the_asymmetric_support

set_option autoImplicit false

namespace Seeker.Persistence270

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

open APFSib.WorldTurned

theorem complete (j : Joint2) (h : ∀ f g, evalPair j f g = 0) : j = zeroJ := by
  let a : Num4 := ⟨1,0,0,0⟩
  let b : Num4 := ⟨0,1,0,0⟩
  let c : Num4 := ⟨0,0,1,0⟩
  let d : Num4 := ⟨0,0,0,1⟩
  have r := h a a
  have x := h a b
  have y := h a c
  have z := h a d
  have l := h c a
  have n := h c b
  have m := h c c
  have t := h c d
  simp [evalPair,evalRow,a,b,c,d] at r x y z l n m t
  apply Prod.ext <;> apply Num4.ext <;> simp [zeroJ,r,x,y,z,l,n,m,t]

theorem killed (i : Bool) (F : JField) (h : apart i F) (R : Pos3 → Pos3)
    (fix : R (place site) = place site)
    (move : atPlace (R (place (corner i))) ∈ images i) (L : Num4 → Num4) :
    ∃ f g, amp F (place (corner i),f) (place site,g) ≠ 0 ∧
      amp F (copyTurn R L (place (corner i),f)) (copyTurn R L (place site,g)) = 0 := by
  have live : ∃ f g, evalPair (F (corner i) site) f g ≠ 0 := by
    by_contra none
    exact h.1 (complete _ (fun a b => by by_contra neg; exact none ⟨a,b,neg⟩))
  obtain ⟨f,g,yes⟩ := live
  refine ⟨f,g,yes,?_⟩
  change evalPair (F (atPlace (R (place (corner i)))) (atPlace (R (place site)))) (L f) (L g) = 0
  rw [fix,show atPlace (place site) = site from rfl,h.2 _ move]
  simp [evalPair,evalRow,zeroJ]

theorem noTurn (i : Bool) (F : JField) (h : apart i F) (R : Pos3 → Pos3)
    (fix : R (place site) = place site)
    (move : atPlace (R (place (corner i))) ∈ images i) (L : Num4 → Num4)
    (k : ℤ) (hk : k ≠ 0) : ¬ factor F (copyTurn R L) k := by
  obtain ⟨f,g,yes,no⟩ := killed i F h R fix move L
  intro ray
  rw [ray _ _] at no
  exact mul_ne_zero hk yes no

theorem noFive (i : Bool) (F : JField) (h : apart i F) (k : ℤ) (hk : k ≠ 0) :
    five F k := by
  exact ⟨noTurn i F h rotX rfl (by simp [images]) _ k hk,
    noTurn i F h rotY rfl (by simp [images]) _ k hk,
    noTurn i F h rotZ rfl (by simp [images]) _ k hk,
    noTurn i F h rotQuarter rfl (by simp [images]) _ k hk,
    noTurn i F h rotThird rfl (by simp [images]) _ k hk⟩

end Seeker.Persistence270
