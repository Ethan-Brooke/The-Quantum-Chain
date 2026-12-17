/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_a_tick_of_the_other_way_and_a_common_turn_cannot_move_the_lower_edge
title: The other clock and the common turn leave the lower edge in place
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: The other clock and the common turn leave the lower edge in place. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_each_representative_of_a_product_launch_has_a_blank_book_and_the_same_two_lower_edges
import Theorems.Thm_APFSeeker_the_lower_occupied_level_moves_one_place_back_when_a_tick_is_reconstructed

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

open APFOne.CornerScalar (field joint num)

theorem sideways (a : Fin 3) {F : JField} {n : ℕ}
    (h : edge n (transpose (tickSecond a F))) : edge n (transpose F) := by
  obtain ⟨lo,p,t,live⟩ := h
  constructor
  · intro q r low
    have z (v : V3) : tickSecond a F r v = zeroJ :=
      congrArg swapJ (lo v r low)
    have e := congrFun (congrFun (pull a F) r) q
    simp [backRow,back,z,zeroJ,field,joint,num,TwoWays.cmul,Num4.ext_iff] at e
    simp [transpose,swapJ,zeroJ,Num4.ext_iff]
    omega
  · refine ⟨p,t,(detected F p).mpr ?_⟩
    obtain ⟨q,ok⟩ := (detected _ _).mp live
    by_contra vanish
    have row (v : V3) : (F p v).1 = ⟨0,0,0,0⟩ := by
      by_contra miss
      exact vanish ⟨v,miss⟩
    apply ok
    change tickField a (fun b => (F p b).1) q = _
    simp [tickField,relay,row]

theorem unturn {F : JField} {n : ℕ} (h : edge n (turnField F)) : edge n F := by
  obtain ⟨lo,q,t,p,live⟩ := h
  refine ⟨?_,q,t,p,?_⟩
  · intro a b low
    have e := lo a b low
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,zeroJ,Num4.ext_iff,Prod.ext_iff] at e
    simp [zeroJ,Num4.ext_iff,Prod.ext_iff]
    tauto
  · simp [TwoWays.secondOpen,SideOpen,turnField,turnJ,turnInPlace,uTurn,qmul] at live
    simp [TwoWays.secondOpen,SideOpen]
    tauto

theorem transposeTurn (F : JField) : transpose (turnField F) = turnField (transpose F) := by
  funext p q
  simp [turnField,turnJ,turnInPlace,uTurn,qmul,transpose,swapJ]

end Seeker.Source242
