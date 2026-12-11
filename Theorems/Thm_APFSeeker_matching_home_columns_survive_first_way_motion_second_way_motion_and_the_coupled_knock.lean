/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_matching_home_columns_survive_first_way_motion_second_way_motion_and_the_coupled_knock
title: The synchronized column comparison is stable under the original motions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, original APFOne and Paper 6 grid, 111A item 3, Seeker 115 and 116.
status: Supplied original world. The arbitrary length criterion is about the original gain.
statement: Each first-way tick and coupled turn preserves the comparison. Each second-way tick consumes one step of the comparison bound. Equal zero patterns supply the initial comparison.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_the_full_second_way_returns_at_home_by_one_scalar_without_leakage_to_the_other_heading

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.MarkGrid (tickField onlyAt behind ahead)
open APFPaper6.MarkWorld (relay)
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField tickFirst tickSecond swapJ zeroJ gainPair onlyAtJ)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.CornerScalar (state joint field num)
open APFOne.LoadedInlet (fly)
open APFOne.TicksBeforePair (site)
open Seeker.FlightSymbol (Slice gain advance impulse exchange)
open Seeker.Dispatch (keys Room)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101 roomAdd101)
open Seeker.Return (satisfies)
open Seeker.Order102 (previous102)
open Seeker.Price086 (bill86)
open Seeker.Reuse116

namespace Seeker.Before117

private theorem commuteView (L : JField → JField)
    (comm : ∀ i F, tickSecond i (L F) = L (tickSecond i F)) (a : Fin 3) (k : ℕ) (F : JField) :
    viewAt a k (L F) = L (viewAt a k F) := by
  have e : align a (L F) = L (align a F) := by
    unfold align
    split
    · rfl
    · split <;> simp only [comm]
  unfold viewAt
  rw [e]
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,fly,comm]

private theorem preserve (L : JField → JField)
    (comm : ∀ i F, tickSecond i (L F) = L (tickSecond i F))
    (scale : ∀ v F, L (field v F) = field v (L F))
    (loc : ∀ (F G : JField), (∀ p, F p site = G p site) → ∀ p, L F p site = L G p site)
    {a : Fin 3} {t : ℕ} {F G : JField} (h : Matches a t F G) : Matches a t (L F) (L G) := by
  intro k hk
  obtain ⟨v,w,hv,hw,eq⟩ := h k hk
  refine ⟨v,w,hv,hw,?_⟩
  rw [commuteView L comm,commuteView L comm]
  have s := loc (field v (viewAt a k F)) (field w (viewAt a k G)) eq
  rw [scale,scale] at s
  exact s

theorem firstMotion (i : Fin 3) {a : Fin 3} {t : ℕ} {F G : JField} (h : Matches a t F G) :
    Matches a t (tickFirst i F) (tickFirst i G) := by
  refine preserve (tickFirst i) (fun k A =>
    (TwoWaysGrid.the_records_of_the_rule_for_the_two_ways_come_to_the_same_in_either_order i k A).symm)
    (fun v A => (CornerScalar.tick v i A).1) ?_ h
  intro A B eq p
  simp only [tickFirst,tickField,eq]

theorem coupledMotion {a : Fin 3} {t : ℕ} {F G : JField} (h : Matches a t F G) :
    Matches a t (turnField F) (turnField G) := by
  have turn (A : JField) : turnField A = field (0,1) A := by
    funext p q
    apply Prod.ext <;> apply Num4.ext <;>
      simp [turnField,turnJ,turnInPlace,uTurn,qmul,field,joint,num,cmul]
  refine preserve turnField ?_ CornerScalar.turn ?_ h
  · intro i A
    rw [turn,turn,(CornerScalar.tick _ _ _).2]
  · intro A B eq p
    simp only [turnField,eq]

theorem secondMotion {a : Fin 3} {t : ℕ} {F G : JField} (h : Matches a (1+t) F G) :
    Matches (a+1) t (tickSecond (a+1) F) (tickSecond (a+1) G) := by
  intro k hk
  fin_cases a
  · change Matches 0 (1+t) F G at h
    have e (A : JField) : viewAt 0 (k+1) A = viewAt (0+1) k (tickSecond (0+1) A) := by
      unfold viewAt
      rw [Function.iterate_succ_apply]
      rfl
    have ok := h (k+1) (by change 2+3*k ≤ t at hk; change 0+3*(k+1) ≤ 1+t; omega)
    rw [e,e] at ok
    exact ok
  · exact h k (by change 1+3*k ≤ t at hk; change 2+3*k ≤ 1+t; omega)
  · exact h k (by change 0+3*k ≤ t at hk; change 1+3*k ≤ 1+t; omega)

theorem matchAtStart {x y : Room} (run : Executes step sameWord.val.2 x y) (n m t : ℕ)
    (same : ∀ k, 3*k ≤ t → (gain (n+k) = (0,0) ↔ gain (m+k) = (0,0))) :
    Matches 0 t (room101 n y).1.2 (room101 m y).1.2 := by
  intro k enough
  obtain ⟨j,loc,_,_⟩ := Seeker.Home100.servedShape run
  have col (d : ℕ) (p : V3) : viewAt 0 k (room101 d y).1.2 p site =
      joint (gain (d+k)) (y.1.2 p site) := by
    change (fly^[k]) ((fly^[d]) y.1.2) p site = _
    rw [← Function.iterate_add_apply,Nat.add_comm k d,loc]
    exact fullColumn (d+k) j p
  have z := same k (by simpa [due] using enough)
  by_cases e : gain (n+k) = (0,0)
  · refine ⟨(1,0),(1,0),by decide,by decide,fun p => ?_⟩
    rw [col,col,e,z.mp e]
  · refine ⟨gain (m+k),gain (n+k),mt z.mpr e,e,fun p => ?_⟩
    rw [col,col]
    apply Prod.ext <;> apply Num4.ext <;> simp [joint,num,cmul] <;> ring

end Seeker.Before117
