/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_the_before_field_fixes_both_flight_lengths_and_the_prepared_field_up_to_one_turn
title: Any blank-book arrival with two live edges has its propagation fixed by the earlier field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: Any blank-book arrival with two live edges has its propagation fixed by the earlier field. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_a_tick_of_the_other_way_and_a_common_turn_cannot_move_the_lower_edge
import Theorems.Thm_APFSeeker_the_two_native_clocks_and_one_common_quarter_phase_determine_the_free_field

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
open APFMark.Inside (twoModulators)

/-- A successful history with blank final book contains no grid make. Its two
flight lengths can be read mathematically from the starting field. -/
theorem recover {g h : Ctx} (w : Word Fr g h) {x : St g} {y : St h}
    (run : Executes step w x y) (blank : ∀ r, y.1.1 r = false)
    (left : edge 0 (transpose y.1.2)) (right : edge 0 y.1.2) :
    ∃ n m, edge n (transpose x.1.2) ∧ edge m x.1.2 ∧
      phaseOf y.1.2 (route n m g.1 x.1.2) ∧
      ∃ v : Word Fr (g.1,twoModulators) (h.1,twoModulators), charge v = ∅ ∧
        ∀ s, ∃ t, Executes step v s t ∧ t.1.2 = route n m g.1 s.1.2 := by
  induction w with
  | nil =>
    cases run
    refine ⟨0,0,left,right,⟨1,0,Or.inl ⟨rfl,rfl⟩,?_⟩,.nil _,rfl,fun s => ⟨s,rfl,rfl⟩⟩
    change x.1.2 = field (1,0) x.1.2
    funext p q
    simp [field,joint,num,TwoWays.cmul]
  | @cons g h k f w ih =>
    have clean : ∀ r, (Sum.inl r : Rec gTwo) ∉ keptFrag gTwo g h f := by
      intro r used
      have yes := (First224.bookLaw _ run r).mpr (Or.inr (Finset.mem_union_left _ used))
      rw [blank] at yes
      contradiction
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := run
    obtain ⟨n,m,a,b,t,v,cost,go⟩ := ih tail blank left right
    cases f with
    | marks => exact ⟨n,m,a,b,t,v,cost,go⟩
    | knockBoth =>
      change edge n (transpose (turnField x.1.2)) at a
      rw [transposeTurn] at a
      refine ⟨n,m,unturn a,unturn b,afterTurn ?_,v,cost,go⟩
      rw [← moveTurn]
      exact t
    | @grid c c' l f =>
      have none (r : TiedGrid.Rc) (key : r ∈ TiedGrid.kf f) : False :=
        clean r (Finset.mem_map.mpr ⟨r,key,rfl⟩)
      cases f with
      | tick1 =>
        refine ⟨n+1,m,retreat (c.1+1) a,sideways (F := transpose x.1.2) (c.1+1) b,t,
          .cons (.grid _ (.tick1 c)) v,?_,?_⟩
        · change ∅ ∪ charge v = ∅
          rw [cost,Finset.empty_union]
        · intro s
          obtain ⟨t,ex,hf⟩ := go (act (.grid _ (.tick1 c)) s)
          exact ⟨t,⟨_,⟨trivial,rfl⟩,ex⟩,hf⟩
      | tick2 =>
        refine ⟨n,m+1,sideways (c.2+1) a,retreat (c.2+1) b,?_,
          .cons (.grid _ (.tick2 c)) v,?_,?_⟩
        change phaseOf y.1.2
          (travel tickSecond m (c.2+1) (travel tickFirst n c.1 (tickSecond (c.2+1) x.1.2))) at t
        rw [sortSecond] at t
        exact t
        · change ∅ ∪ charge v = ∅
          rw [cost,Finset.empty_union]
        · intro s
          obtain ⟨z,ex,hf⟩ := go (act (.grid _ (.tick2 c)) s)
          refine ⟨z,⟨_,⟨trivial,rfl⟩,ex⟩,?_⟩
          change z.1.2 = travel tickSecond m (c.2+1)
            (travel tickFirst n c.1 (tickSecond (c.2+1) s.1.2)) at hf
          rw [sortSecond] at hf
          exact hf
      | rd | rdPair => exact ⟨n,m,a,b,t,v,cost,go⟩
      | mk bit p s => exact (none (TiedGrid.wayRec bit c p s) (Finset.mem_singleton_self _)).elim
      | mkPair p s => exact (none (TiedGrid.pairRec c p s) (Finset.mem_singleton_self _)).elim

end Seeker.Source242
