/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_the_upper_edge_of_either_way_must_exist_before_each_tick
title: A live upper boundary also propagates backwards through either kind of tick and the coupled turn
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: A live upper boundary also propagates backwards through either kind of tick and the coupled turn. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoLiveEdgesOfAFullIncomingPair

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

theorem upperBack (a : Fin 3) {F : JField} {n : ℕ}
    (h : upper n (tickSecond a F)) : upper (n+1) F := by
  have eq (p q : V3) := congrFun (congrFun (pull a F) p) q
  obtain ⟨hi,q,t,p,live⟩ := h
  constructor
  · intro r v big
    have x := eq r v
    have a₁ := hi r (ahead a v) (by rw [(Coupling.neighbors v a).2]; omega)
    have a₂ := hi r (behind a v) (by rw [(Coupling.neighbors v a).1]; omega)
    simp [backRow,back,a₁,a₂,zeroJ,field,joint,num,TwoWays.cmul,Num4.ext_iff] at x
    simp [zeroJ,Prod.ext_iff,Num4.ext_iff]
    omega
  · have hv := (Coupling.neighbors q a).2
    refine ⟨ahead a q,by omega,p,?_⟩
    have e := eq p (ahead a q)
    have u : behind a (ahead a q) = q := by cases q; fin_cases a <;> simp [ahead,behind]
    have v := hi p (ahead a (ahead a q)) (by rw [(Coupling.neighbors _ _).2]; omega)
    simp [backRow,back,u,v,zeroJ,field,joint,num,TwoWays.cmul,Num4.ext_iff] at e
    simp [TwoWays.secondOpen,SideOpen] at live ⊢
    omega

theorem belowRow (F : JField) (q : V3) :
    openSecondAt q false (transpose F) ↔ ∃ p, (F q p).2 ≠ ⟨0,0,0,0⟩ := by
  simp [transpose,openSecondAt,swapJ,TwoWays.secondOpen,SideOpen,Num4.ext_iff]
  exact exists_congr fun _ => by tauto

theorem upperAcross (a : Fin 3) {F : JField} {n : ℕ}
    (h : upper n (transpose (tickSecond a F))) : upper n (transpose F) := by
  obtain ⟨hi,p,t,live⟩ := h
  constructor
  · intro q r big
    have z (v : V3) : tickSecond a F r v = zeroJ :=
      congrArg swapJ (hi v r big)
    have e := congrFun (congrFun (pull a F) r) q
    simp [backRow,back,z,zeroJ,field,joint,num,TwoWays.cmul,Num4.ext_iff] at e
    simp [transpose,swapJ,zeroJ,Num4.ext_iff]
    omega
  · refine ⟨p,t,(belowRow F p).mpr ?_⟩
    obtain ⟨q,ok⟩ := (belowRow _ _).mp live
    by_contra vanish
    have rowZero (v : V3) : (F p v).2 = ⟨0,0,0,0⟩ := by
      by_contra miss
      exact vanish ⟨v,miss⟩
    apply ok
    change tickField a (fun b => (F p b).2) q = _
    simp [tickField,relay,rowZero]

theorem upperTurn {F : JField} {n : ℕ} (h : upper n (turnField F)) : upper n F := by
  obtain ⟨hi,q,t,p,live⟩ := h
  refine ⟨?_,q,t,p,?_⟩
  · intro a b big
    have e := hi a b big
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,zeroJ,Num4.ext_iff,Prod.ext_iff] at e
    simp [zeroJ,Num4.ext_iff,Prod.ext_iff]
    tauto
  · simp [TwoWays.secondOpen,SideOpen,turnField,turnJ,turnInPlace,uTurn,qmul] at live
    simp [TwoWays.secondOpen,SideOpen]
    tauto

end Seeker.Loader244
