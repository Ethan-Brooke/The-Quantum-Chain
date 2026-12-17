/-
APF Foundation Ledger — private research, Seeker 210
name: APFSeeker_every_three_key_reach_from_the_original_service_is_odd_under_the_joint_reflection
title: The original service and every three-key extension have vanishing diagonal at aligned home
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209. Original APFOne fragment semantics.
statement: The original service and every three-key extension have vanishing diagonal at aligned home. Scope is the original spent union on the indicated rooms and the separately priced tests.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_count_sign_puts_the_exchange_in_the_hidden_part_of_the_served_field
import Theorems.Thm_APFSeeker_one_fresh_test_is_necessary_and_sufficient_to_break_a_three_key_comparison

set_option autoImplicit false
namespace Seeker.Profile210
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ madePairF)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.CornerScalar (field joint num)
open APFOne.OccupiedFlight APFOne.TurnWriter
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
noncomputable section

open APFOne.LoadedInlet (fly)

theorem resetOdd (F : JField) :
    reflect (0,0) (madePairF site false F) = field (-1,0) (madePairF site false F) := by
  have at0 (p : V3) : mirror p = site ↔ p = site := by simp [mirror,site,V3.ext_iff]
  funext p q
  by_cases e : p = site ∧ q = site <;>
    simp [reflect,leftR,rightR,Mirror209.flip,reflectAt,Before117.spin,swapJ,madePairF,
      onlyAtJ,at0,e,gainPair,field,joint,num,cmul,zeroJ]

theorem oddFrag {g h : Ctx} (f : Fr g h) (x : St g) (k : keptFrag gTwo g h f ⊆ keys)
    (sc : reflect g.1 x.1.2 = field (-1,0) x.1.2) :
    reflect h.1 (act f x).1.2 = field (-1,0) (act f x).1.2 := by
  have used (r : TiedGrid.Rc) (mm : Sum.inl r ∈ keys) : r = TiedGrid.pairRec (0,0) site false := by
    change Sum.inl r ∈ resource gTwo (pKeepTwo site).val at mm
    rw [ServingMotion.original_records] at mm
    simpa [inlE,inrE] using mm
  cases f with
  | marks _ _ => exact sc
  | knockBoth g =>
    change reflect g (turnField x.1.2) = field (-1,0) (turnField x.1.2)
    rw [turnR,sc,CornerScalar.turn]
  | @grid a b u f =>
    cases f with
    | rd _ _ _ | rdPair _ _ => exact sc
    | tick1 =>
      exact (firstR _ _ _).trans ((congrArg (tickFirst _) sc).trans (CornerScalar.tick _ _ _).1)
    | tick2 =>
      exact (secondR _ _ _).trans ((congrArg (tickSecond _) sc).trans (CornerScalar.tick _ _ _).2)
    | mk w p s =>
      have e := used (TiedGrid.wayRec w a p s) (k (by simp [keptFrag,TiedGrid.kf,inlE]))
      simp [TiedGrid.wayRec,TiedGrid.pairRec] at e
    | mkPair p s =>
      obtain ⟨i,j⟩ := a
      have e := used (TiedGrid.pairRec (i,j) p s) (k (by simp [keptFrag,TiedGrid.kf,inlE]))
      simp only [TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      exact resetOdd x.1.2

theorem oddReach {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h} (e : Executes step w x y)
    (k : charge w ⊆ keys) (s : reflect g.1 x.1.2 = field (-1,0) x.1.2) :
    reflect h.1 y.1.2 = field (-1,0) y.1.2 := by
  induction w with
  | nil _ => cases e; exact s
  | cons f u ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := e
    change keptFrag gTwo _ _ f ∪ charge u ⊆ keys at k
    obtain ⟨a,b⟩ := Finset.union_subset_iff.mp k
    exact ih tail b (oddFrag f _ a s)

theorem noDiagonal (x : Room) (s : reflect (0,0) x.1.2 = field (-1,0) x.1.2) :
    ¬ ∃ z, Executes step (ask true) x z := by
  have h := congrFun (congrFun s site) site
  let J := x.1.2 site site
  change ((⟨J.1.r,J.1.x,-J.1.y,-J.1.z⟩,⟨-J.2.r,-J.2.x,- -J.2.y,- -J.2.z⟩) : Joint2) = joint (-1,0) J at h
  simp [joint,num,cmul,Prod.ext_iff,Num4.ext_iff] at h
  rw [ask,runOne]
  change ¬ gainPair true J ≠ zeroJ
  apply not_not.mpr
  ext <;> simp only [gainPair,zeroJ] <;> omega
end

end Seeker.Profile210
