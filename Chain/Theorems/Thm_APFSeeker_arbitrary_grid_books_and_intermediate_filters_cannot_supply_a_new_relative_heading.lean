/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_arbitrary_grid_books_and_intermediate_filters_cannot_supply_a_new_relative_heading
title: Any executed route into the full focus is free propagation up to a common unit even with prior records
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: Any executed route into the full focus is free propagation up to a common unit even with prior records. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_upper_edge_of_either_way_must_exist_before_each_tick
import Theorems.Thm_APFSeeker_no_last_acquisition_leaves_both_required_edges_and_the_two_live_columns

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

theorem atHome (u : Joint2) (h : light u) : shape 0 0 (onlyAtJ site site u) := by
  have none (q : V3) (ne : height q ≠ 0) : q ≠ site := by
    rintro rfl
    exact ne rfl
  refine ⟨⟨?_,site,rfl,site,?_⟩,⟨?_,site,rfl,site,?_⟩,⟨?_,site,rfl,site,?_⟩,
    ⟨?_,site,rfl,site,?_⟩,?_⟩
  · intro p q k
    simp [transpose,onlyAtJ,none q (by omega),zeroJ,swapJ]
  · simp [transpose,onlyAtJ,TwoWays.secondOpen,swapJ,SideOpen]
    simp [light,bothColumns,SideOpen] at h
    tauto
  · intro p q k
    simp [transpose,onlyAtJ,none q (by omega),zeroJ,swapJ]
  · simp [transpose,onlyAtJ,TwoWays.secondOpen,swapJ,SideOpen]
    simp [light,bothColumns,SideOpen] at h
    tauto
  · intro p q k
    simp [onlyAtJ,none q (by omega)]
  · simpa [onlyAtJ] using (show TwoWays.secondOpen true u from Or.inl h.1.1)
  · intro p q k
    simp [onlyAtJ,none q (by omega)]
  · simpa [onlyAtJ] using (show TwoWays.secondOpen false u from Or.inl h.1.2)
  · simpa [onlyAtJ] using h.1

theorem unwind {n m : ℕ} {F : JField} (h : shape n m (turnField F)) : shape n m F := by
  obtain ⟨a,b,c,d,e⟩ := h
  rw [transposeTurn] at a b
  refine ⟨unturn a,upperTurn b,unturn c,upperTurn d,fun i j => ?_⟩
  have z := e i j
  simp [bothColumns,SideOpen,turnField,turnJ,turnInPlace,uTurn,qmul] at z
  simp [bothColumns,SideOpen]
  tauto

/-- No empty-book hypothesis. The two terminal clocks are those of the launch. -/
theorem rigidity {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (e : Executes step w x y) (terminal : shape 0 0 y.1.2) :
    ∃ n m, shape n m x.1.2 ∧ phaseOf y.1.2 (route n m g.1 x.1.2) := by
  induction w with
  | nil =>
    cases e
    refine ⟨0,0,terminal,1,0,Or.inl ⟨rfl,rfl⟩,?_⟩
    change x.1.2 = field (1,0) x.1.2
    funext p q
    simp [field,joint,num,TwoWays.cmul]
  | @cons g h k f w ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := e
    obtain ⟨n,m,t,u⟩ := ih tail terminal
    cases f with
    | marks => exact ⟨n,m,t,u⟩
    | knockBoth =>
      refine ⟨n,m,unwind t,afterTurn ?_⟩
      rw [← moveTurn]
      exact u
    | @grid c c' l f =>
      cases f with
      | tick1 =>
        obtain ⟨a,b,d,e,_⟩ := t
        exact ⟨n+1,m,⟨retreat (c.1+1) a,upperBack (c.1+1) b,
          sideways (F := transpose x.1.2) (c.1+1) d,upperAcross (F := transpose x.1.2) (c.1+1) e,
          fun bad => by omega⟩,u⟩
      | tick2 =>
        obtain ⟨a,b,d,e,_⟩ := t
        refine ⟨n,m+1,⟨sideways (c.2+1) a,upperAcross (c.2+1) b,
          retreat (c.2+1) d,upperBack (c.2+1) e,fun _ bad => by omega⟩,?_⟩
        change phaseOf y.1.2
          (travel tickSecond m (c.2+1) (travel tickFirst n c.1 (tickSecond (c.2+1) x.1.2))) at u
        rw [sortSecond] at u
        exact u
      | rd | rdPair => exact ⟨n,m,t,u⟩
      | mk b p s => exact (neither p b s _ n m t).elim
      | mkPair p s => exact (noPair p s _ n m t).elim

end Seeker.Loader244
