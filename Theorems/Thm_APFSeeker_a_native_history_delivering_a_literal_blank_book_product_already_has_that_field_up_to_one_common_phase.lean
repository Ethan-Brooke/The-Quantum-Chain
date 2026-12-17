/-
APF Foundation Ledger — private research, Seeker 241
name: APFSeeker_a_native_history_delivering_a_literal_blank_book_product_already_has_that_field_up_to_one_common_phase
title: Blank book product delivery requires that field up to one common phase even for distinct preparation words
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord, Homes223 and Seeker 240.
statement: Blank book product delivery requires that field up to one common phase even for distinct preparation words. The world and its designated carrier are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_neither_grid_tick_can_deliver_a_literal_product_even_up_to_a_common_phase

set_option autoImplicit false

namespace Seeker.Source241

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.Fork240

open APFOne.CornerScalar (field joint num)

theorem literal (i j : Bool) : orbit i j (cross i j).1.2 := by
  refine ⟨1,0,Or.inl ⟨rfl,rfl⟩,?_⟩
  funext p q
  simp [field,joint,num,TwoWays.cmul]

theorem beforeTurn (i j : Bool) (F : JField) (h : orbit i j (turnField F)) :
    orbit i j F := by
  obtain ⟨a,b,u,e⟩ := h
  refine ⟨b,-a,by unfold unitPhase at *; omega,?_⟩
  funext p q
  have eq := congrFun (congrFun e p) q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,field,joint,num,TwoWays.cmul,
      Prod.ext_iff,Num4.ext_iff] at eq ⊢ <;> omega

theorem disjoint {i j k l : Bool} {F : JField} (h : orbit i j F) (e : orbit k l F) :
    i = k ∧ j = l := by
  obtain ⟨a,b,ha,rfl⟩ := h
  obtain ⟨c,d,hc,eq⟩ := e
  have x := congrFun (congrFun eq site) site
  change joint (a,b) (onlyAtJ site site (factors i j) site site) =
    joint (c,d) (onlyAtJ site site (factors k l) site site) at x
  unfold unitPhase at *
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [onlyAtJ,joint,num,TwoWays.cmul,factors,pairOf,Prod.ext_iff,Num4.ext_iff] at x ⊢ <;> omega

theorem traceBack (i j : Bool) {g h : Ctx} (w : Word Fr g h)
    {x : St g} {y : St h} (run : Executes step w x y)
    (blank : ∀ r, y.1.1 r = false) (o : orbit i j y.1.2) : orbit i j x.1.2 := by
  induction w with
  | nil => cases run; exact o
  | @cons g h k f w ih =>
    have clean : ∀ r, (Sum.inl r : Rec gTwo) ∉ keptFrag gTwo g h f := by
      intro r used
      have yes := (First224.bookLaw _ run r).mpr (Or.inr (Finset.mem_union_left _ used))
      rw [blank] at yes
      contradiction
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := run
    have atCut := ih tail blank o
    cases f with
    | marks => exact atCut
    | knockBoth => exact beforeTurn i j x.1.2 atCut
    | @grid c c' m f =>
      have none (r : TiedGrid.Rc) (key : r ∈ TiedGrid.kf f) : False :=
        clean r (Finset.mem_map.mpr ⟨r,key,rfl⟩)
      cases f with
      | tick1 => exact (noFirst i j (c.1+1) x.1.2 atCut).elim
      | tick2 => exact (noSecond i j (c.2+1) x.1.2 atCut).elim
      | rd | rdPair => exact atCut
      | mk b p s => exact (none (TiedGrid.wayRec b c p s) (Finset.mem_singleton_self _)).elim
      | mkPair p s => exact (none (TiedGrid.pairRec c p s) (Finset.mem_singleton_self _)).elim

/-- Even two differently chosen words with different initial memories cannot
load distinct exact product labels from one common initial grid. -/
theorem commonField {g h : Ctx} (u : Word Fr g gTwo) (v : Word Fr h gTwo)
    {x : St g} {y : St h} (same : x.1.2 = y.1.2) (i j k l : Bool)
    (a : Executes step u x (cross i j)) (b : Executes step v y (cross k l)) :
    i = k ∧ j = l := by
  have hx := traceBack i j _ a (fun _ => rfl) (literal i j)
  have hy := traceBack k l _ b (fun _ => rfl) (literal k l)
  rw [same] at hx
  exact disjoint hx hy

end Seeker.Source241
