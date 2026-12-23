/-
name: APFVoid_no_list_of_linked_ticks_walks_back_turns_and_makes_from_the_one_packet_start_reaches_either_signed_field
title: No list of linked ticks, walks back, turns and makes from the one-packet start reaches either signed field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A field just after a tick, a walk back or a make fails a seven-place test that both signed fields pass.
 2. The test survives turns cell by cell. So the last such command would have been none, and the start has no second packet.
 3. This holds for every choice of links, axes and length, and at any price.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheSevenPlaceTestOfTheReferenceTheSignedTargetAndPreparedFields
import Theorems.Thm_APFVoid_the_linked_ticks_the_walk_back_turns_and_grid_makes_are_all_steps_of_that_kind_and_a_tick_and_its_walk_back_change_the_reference
import Definitions.Def_APFVoid_TheWalkBackThroughTheSameLinksForEitherWay

set_option autoImplicit false

namespace Astra.SpatialEndpoint093

open APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ swapJ)

open TicksBeforePair (site)

open APFSib.Links APFSib.Undoing

open PortFlight093 (seed)

open InletWiring093 (right)

open InletRelay093 (Setting route)

open FixedReference093 (home)

open SpatialSuppliers093 (backFirst backSecond)

private theorem rowsForward (b : Bool) (k : Fin 3) (L : V3 → ZMod 4) (F : JField) :
    row b (forward b k L F) = tickThrough k L (row b F) := by cases b <;> rfl

private theorem rowsBack (b : Bool) (k : Fin 3) (L : V3 → ZMod 4) (F : JField) :
    row b (backward b k L F) = tickBack k L (row b F) := by cases b <;> rfl

theorem signedTarget (s : Setting) (on : s ≠ .bypass) : Target (route s seed) := by
  refine ⟨⟨0,?_,?_⟩,?_⟩
  · rw [InletRelay093.sameReference,FixedReference093.seedHome]; rfl
  · intro k; fin_cases k <;> cases s <;> decide +kernel
  · cases s <;> first | contradiction | decide +kernel

private theorem phaseParity (n : ZMod 4) (a : Num4) :
    upper (iPow n a) = upper a ∧ lower (iPow n a) = lower a := by
  have iter (m : ℕ) : upper (iTurn^[m] a) = upper a ∧ lower (iTurn^[m] a) = lower a := by
    induction m with
    | zero => exact ⟨rfl,rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      simp only [iTurn_apply,upper,lower] at ih ⊢
      constructor <;> omega
  exact iter n.val

/-- These two outgoing halves are emitted by one and the same neighbor. -/
theorem pairedTrace (k : Fin 3) (L : V3 → ZMod 4) (f : V3 → Num4) :
    upper (tickThrough k L f site) = lower (tickThrough k L f (twoBack k)) := by
  change upper (iPow _ (MarkWorld.relay (f (MarkGrid.behind k site)))) =
    lower (iPow (-(L (twoBack k))) (MarkWorld.relay (f (MarkGrid.ahead k (twoBack k)))))
  rw [(phaseParity _ _).1,(phaseParity _ _).2]
  simp only [twoBack,APFSib.Links.ahead_behind,upper,lower,MarkWorld.relay]
  omega

private theorem homeTest (n : ZMod 4) (b : Bool) :
    upper (orient b (jointPow n home)).1 = 1 ∧ ¬ crossed (orient b (jointPow n home)).1 := by
  fin_cases n <;> cases b <;> unfold crossed <;> decide +kernel

private theorem atHome {F : JField} {n : ZMod 4} (b : Bool) (h : F site site = jointPow n home) :
    row b F site = (orient b (jointPow n home)).1 := by cases b <;> simp [row,h]

private theorem atBack {F : JField} (b : Bool) (k : Fin 3)
    (h : F (twoBack k) site = zeroJ ∧ F site (twoBack k) = zeroJ) :
    row b F (twoBack k) = Z := by cases b <;> simp [row,h.1,h.2,orient,zeroJ,swapJ]

theorem lastForward (F : JField) (b : Bool) (k : Fin 3) (L : V3 → ZMod 4) :
    ¬ Reference (forward b k L F) := by
  rintro ⟨n,h,clear⟩
  have e := pairedTrace k L (row b F)
  rw [← rowsForward,atHome b h,atBack b k (clear k),(homeTest n b).1] at e
  contradiction

theorem lastBack (F : JField) (b : Bool) (k : Fin 3) (L : V3 → ZMod 4) :
    ¬ Reference (backward b k L F) := by
  rintro ⟨n,h,_⟩
  have crossedBack (a : Num4) : crossed (relayBack a) := by
    simp only [crossed,relayBack]; constructor <;> omega
  have e : crossed (row b (backward b k L F) site) := by
    rw [rowsBack]; exact crossedBack _
  rw [atHome b h] at e
  exact (homeTest n b).2 e

private theorem sumPow (n m : ZMod 4) (j : TwoWays.Joint2) :
    jointPow n (jointPow m j) = jointPow (n+m) j := by simp [jointPow,iPow_add]

theorem phaseBefore {F : JField} (g : V3 → V3 → ZMod 4) :
    Reference (turnJointAt g F) → Reference F := by
  rintro ⟨n,h,clear⟩
  refine ⟨-(g site site)+n,?_,?_⟩
  · change jointPow _ _ = _ at h
    have t := congrArg (jointPow (-(g site site))) h
    simpa [sumPow,jointPow,iPow_zero,← iPow_add] using t
  · intro k
    exact ⟨(jointPow_eq_zeroJ_iff _ _).mp (clear k).1,(jointPow_eq_zeroJ_iff _ _).mp (clear k).2⟩

theorem lastWayMake (F : JField) (w : Bool) (p : V3) (s : Bool) :
    ¬ Reference (TwoWaysGrid.madeF w p s F) := by
  rintro ⟨n,h,_⟩
  have odd : fourOdd (jointPow n home) := by
    fin_cases n <;> unfold fourOdd <;> decide +kernel
  rw [← h] at odd
  cases w <;> cases s <;> by_cases loc : site = p <;>
    simp [fourOdd,upper,lower,TwoWaysGrid.madeF,TwoWaysGrid.madeFirstF,TwoWaysGrid.madeSecondF,
      TwoWays.gainFirst,TwoWays.gainSecond,MarkWorld.partOn,loc,zeroJ] at odd

theorem lastPairMake (F : JField) (p : V3) (s : Bool) : ¬ Reference (TwoWaysGrid.madePairF p s F) := by
  rintro ⟨n,h,_⟩
  have odd : fourOdd (jointPow n home) := by
    fin_cases n <;> unfold fourOdd <;> decide +kernel
  rw [← h] at odd
  cases s <;> by_cases loc : site = p <;>
    simp [fourOdd,upper,lower,TwoWaysGrid.madePairF,TwoWaysGrid.onlyAtJ,TwoWaysGrid.gainPair,loc,zeroJ] at odd

theorem noTarget {F : JField} (h : Prepared F) : ¬ Target F := by
  induction h with
  | start => exact fun t => t.2 PortFlight093.initial.1
  | phase _ g ih =>
    rintro ⟨ref,live⟩; apply ih
    exact ⟨phaseBefore g ref,fun empty => live (by simp [turnJointAt,empty,jointPow_zeroJ])⟩
  | hop _ b k L _ => exact fun t => lastForward _ b k L t.1
  | back _ b k L _ => exact fun t => lastBack _ b k L t.1
  | wayMake _ w p s _ => exact fun t => lastWayMake _ w p s t.1
  | make _ p s _ => exact fun t => lastPairMake _ p s t.1

theorem signedEndpoint (s : Setting) (on : s ≠ .bypass) :
    ¬ Prepared (InletRelay093.goalField s) := by
  rw [← InletRelay093.exactField]
  exact fun run => noTarget run (signedTarget s on)

end Astra.SpatialEndpoint093
