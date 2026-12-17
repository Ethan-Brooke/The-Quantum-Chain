/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_the_initial_occupied_edges_are_fixed_by_the_full_admission_profile
title: Comparing one native address at a time fixes both occupied boundaries even on arbitrary earlier grids
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: Comparing one native address at a time fixes both occupied boundaries even on arbitrary earlier grids. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_tick_of_the_other_way_and_a_common_turn_cannot_move_the_lower_edge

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

theorem probeAt (C : NNReal) (hc : 1 ≤ C) {x y : Room}
    (eq : Return.cls C x = Return.cls C y) (w b : Bool) (q : V3) :
    openAt w q b x.1.2 ↔ openAt w q b y.1.2 := by
  let f : Fr gTwo gTwo := .grid _ (.mk (0,0) w q b)
  let v := Word.single f
  have fee : calibration gTwo (charge v) ≤ cap C gTwo := by
    have cost : charge v = {Sum.inl (TiedGrid.wayRec w (0,0) q b)} := by
      simp [v,f,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE]
    rw [cost]
    exact le_trans (by simp [calibration]) (capacity C hc)
  have test (s : Room) : InClass C gTwo s ⟨gTwo,v⟩ ↔ openAt w q b s.1.2 :=
    ⟨fun ⟨⟨_,_,h,_⟩,_⟩ => h.1,fun yes => ⟨⟨_,_,⟨yes,rfl⟩,rfl⟩,fee⟩⟩
  exact (test x).symm.trans ((sameAt C eq v).trans (test y))

theorem transferEdge {F G : JField} {n : ℕ}
    (views : ∀ q b, openSecondAt q b F ↔ openSecondAt q b G) (h : edge n F) :
    edge n G := by
  obtain ⟨bound,q,t,ok⟩ := h
  refine ⟨?_,q,t,(views q true).mp ok⟩
  intro p v below
  have absent (b : Bool) : ¬ TwoWays.secondOpen b (G p v) := by
    intro live
    obtain ⟨r,k⟩ := (views v b).mpr ⟨p,live⟩
    rw [bound _ _ below] at k
    cases b <;> simp [TwoWays.secondOpen,SideOpen,zeroJ] at k
  have a := absent true
  have b := absent false
  simp [TwoWays.secondOpen,SideOpen] at a b
  simp [zeroJ,Prod.ext_iff,Num4.ext_iff,a,b]

theorem leftView (F : JField) (q : V3) (b : Bool) :
    openSecondAt q b (transpose F) ↔ openAt true q b F := by
  cases b
  · simp [transpose,openSecondAt,openAt,TwoWaysGrid.openFirstAt,swapJ,TwoWays.secondOpen,
      SideOpen,TwoWays.firstOpen,Num4.ext_iff]
    exact exists_congr fun _ => by tauto
  · exact detected F q

theorem sameEdges (C : NNReal) (hc : 1 ≤ C) {x y : Room}
    (eq : Return.cls C x = Return.cls C y) {n m : ℕ}
    (a : edge n (transpose x.1.2)) (b : edge m x.1.2) :
    edge n (transpose y.1.2) ∧ edge m y.1.2 := by
  refine ⟨transferEdge ?_ a,transferEdge (fun q s => probeAt C hc eq false s q) b⟩
  intro q s
  rw [leftView,leftView,probeAt C hc eq]

end Seeker.Source242
