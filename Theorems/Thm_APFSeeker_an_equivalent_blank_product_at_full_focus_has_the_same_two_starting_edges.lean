/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_an_equivalent_blank_product_at_full_focus_has_the_same_two_starting_edges
title: A substitute with all original continuation readings must have a blank book and the same lower edges
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: A substitute with all original continuation readings must have a blank book and the same lower edges. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_even_different_words_from_a_common_grid_can_only_supply_one_ratio_at_the_inlet

set_option autoImplicit false

namespace Seeker.Loader244

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)

open APFPaper6.TwoWaysGrid (openAt)

/-- Generalization of Source242.sight and edges to arbitrary fully live joints. -/
theorem allSight (C : NNReal) (hc : 1 ≤ C) {y : Room} (u : Joint2) (live : light u)
    (eq : Return.cls C y = Return.cls C (initial u)) (b : Bool) (p : V3) (s : Bool) :
    openAt b p s y.1.2 ↔ p = site := by
  let f : Fr gTwo gTwo := .grid _ (.mk (0,0) b p s)
  let w := Word.single f
  have fee : calibration gTwo (charge w) ≤ cap C gTwo := by
    have cost : charge w = {Sum.inl (TiedGrid.wayRec b (0,0) p s)} := by
      simp [w,f,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE]
    rw [cost]
    exact le_trans (by simp [calibration]) (capacity C hc)
  have test (x : Room) : InClass C gTwo x ⟨gTwo,w⟩ ↔ openAt b p s x.1.2 :=
    ⟨fun ⟨⟨_,_,h,_⟩,_⟩ => h.1,fun yes => ⟨⟨_,_,⟨yes,rfl⟩,rfl⟩,fee⟩⟩
  rw [← test y,sameAt C eq w,test]
  change openAt b p s (onlyAtJ site site u) ↔ _
  constructor
  · intro ok
    by_contra h
    cases b
    · obtain ⟨q,e⟩ := ok
      cases s <;> simp [onlyAtJ,h,TwoWays.secondOpen,SideOpen,zeroJ] at e
    · obtain ⟨q,e⟩ := ok
      cases s <;> simp [onlyAtJ,h,TwoWays.firstOpen,zeroJ] at e
  · rintro rfl
    cases b <;> refine ⟨site,?_⟩ <;> cases s <;>
      simp [onlyAtJ,TwoWays.firstOpen,TwoWays.secondOpen,SideOpen,Num4.ext_iff] <;>
      simp [light,bothColumns,SideOpen] at live <;> tauto

theorem needEdges (C : NNReal) (hc : 1 ≤ C) {y : Room} (u : Joint2) (live : light u)
    (eq : Return.cls C y = Return.cls C (initial u)) :
    (∀ r, y.1.1 r = false) ∧ edge 0 (transpose y.1.2) ∧ edge 0 y.1.2 := by
  have off (p : V3) (lt : height p < -((0:ℕ):ℤ)) : p ≠ site := by
    intro e
    rw [e] at lt
    exact (lt_irrefl (0:ℤ)) lt
  refine ⟨?_,⟨?_,site,rfl,(detected _ _).mpr ((allSight C hc u live eq true site true).mpr rfl)⟩,
    ?_,site,rfl,(allSight C hc u live eq false site true).mpr rfl⟩
  · intro r
    obtain ⟨g,w,_,test⟩ := observe C hc r
    by_contra k
    have lit : y.1.1 r = true := by simpa using k
    rw [← test y,sameAt C eq w,test] at lit
    exact Bool.false_ne_true lit
  · intro p q lo
    have h (b : Bool) : ¬ TwoWays.firstOpen b (y.1.2 q p) :=
      fun msg => off q lo ((allSight C hc u live eq true q b).mp ⟨p,msg⟩)
    have a := h true
    have b := h false
    simp [TwoWays.firstOpen] at a b
    simp [transpose,swapJ,a,b,zeroJ]
  · intro p q lo
    have h (b : Bool) : ¬ TwoWays.secondOpen b (y.1.2 p q) :=
      fun msg => off q lo ((allSight C hc u live eq false q b).mp ⟨p,msg⟩)
    have a := h true
    have b := h false
    simp [TwoWays.secondOpen,SideOpen] at a b
    simp [zeroJ,Prod.ext_iff,Num4.ext_iff,a,b]

end Seeker.Loader244
