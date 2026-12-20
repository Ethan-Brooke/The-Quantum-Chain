/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_each_representative_of_a_product_launch_has_a_blank_book_and_the_same_two_lower_edges
title: One-address tests fix the blank book and the lower occupied levels for every product representative
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: One-address tests fix the blank book and the lower occupied levels for every product representative. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheLowerEdgesAndTheThreeTickPreparationOfAProductClass

set_option autoImplicit false

namespace Seeker.Source242

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond swapJ openAt openSecondAt)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay SideOpen)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Coupling (height)
open Seeker.Fork240 Seeker.Source241

theorem sight (C : NNReal) (hc : 1 ≤ C) {y : Room} (i j : Bool)
    (eq : Return.cls C y = Return.cls C (cross i j)) (b : Bool) (p : V3) (s : Bool) :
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
  change openAt b p s (onlyAtJ site site (factors i j)) ↔ _
  constructor
  · intro ok
    by_contra h
    cases b
    · obtain ⟨q,e⟩ := ok
      cases s <;> simp [onlyAtJ,h,TwoWays.secondOpen,SideOpen,zeroJ] at e
    · obtain ⟨q,e⟩ := ok
      cases s <;> simp [onlyAtJ,h,TwoWays.firstOpen,zeroJ] at e
  · rintro rfl
    cases b <;> refine ⟨site,?_⟩ <;> cases i <;> cases j <;> cases s <;>
      simp [onlyAtJ,factors,pairOf,TwoWays.cmul,TwoWays.firstOpen,TwoWays.secondOpen,SideOpen]

theorem detected (F : JField) (q : V3) :
    openSecondAt q true (transpose F) ↔ openAt true q true F := by
  simp [transpose,openSecondAt,openAt,TwoWaysGrid.openFirstAt,swapJ,TwoWays.secondOpen,
    SideOpen,TwoWays.firstOpen,Num4.ext_iff]
  exact exists_congr fun _ => by tauto

theorem edges (C : NNReal) (hc : 1 ≤ C) {y : Room} (i j : Bool)
    (eq : Return.cls C y = Return.cls C (cross i j)) :
    (∀ r, y.1.1 r = false) ∧ edge 0 (transpose y.1.2) ∧ edge 0 y.1.2 := by
  have off (p : V3) (lt : height p < -((0:ℕ):ℤ)) : p ≠ site := by
    intro e
    rw [e] at lt
    exact (lt_irrefl (0:ℤ)) lt
  refine ⟨?_,⟨?_,site,rfl,(detected _ _).mpr ((sight C hc i j eq true site true).mpr rfl)⟩,
    ?_,site,rfl,(sight C hc i j eq false site true).mpr rfl⟩
  · intro r
    obtain ⟨g,w,_,test⟩ := observe C hc r
    by_contra k
    have lit : y.1.1 r = true := by simpa using k
    rw [← test y,sameAt C eq w,test] at lit
    exact Bool.false_ne_true lit
  · intro p q lo
    have h (b : Bool) : ¬ TwoWays.firstOpen b (y.1.2 q p) :=
      fun u => off q lo ((sight C hc i j eq true q b).mp ⟨p,u⟩)
    have a := h true
    have b := h false
    simp [TwoWays.firstOpen] at a b
    simp [transpose,swapJ,a,b,zeroJ]
  · intro p q lo
    have h (b : Bool) : ¬ TwoWays.secondOpen b (y.1.2 p q) :=
      fun u => off q lo ((sight C hc i j eq false q b).mp ⟨p,u⟩)
    have a := h true
    have b := h false
    simp [TwoWays.secondOpen,SideOpen] at a b
    simp [zeroJ,Prod.ext_iff,Num4.ext_iff,a,b]

end Seeker.Source242
