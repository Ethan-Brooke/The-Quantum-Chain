/-
APF Foundation Ledger — private research, Seeker 242
name: APFSeeker_one_earlier_physical_class_can_supply_at_most_one_of_the_two_joint_answers
title: Two distinct preparations from equivalent earlier rooms cannot disagree on the joint answer
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, FirstPairRecord and Seeker 241.
statement: Two distinct preparations from equivalent earlier rooms cannot disagree on the joint answer. The original world and its typed words are supplied.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_one_earlier_field_cannot_choose_between_matching_and_crossed_physical_launches
import Theorems.Thm_APFSeeker_the_initial_occupied_edges_are_fixed_by_the_full_admission_profile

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

theorem commonProbe (C : NNReal) (hc : 1 ≤ C) {x y s t : Room}
    (eq : Return.cls C x = Return.cls C y) (v : Word Fr gTwo gTwo)
    (free : charge v = ∅) (a : Executes step v x s) (b : Executes step v y t) :
    opposed (s.1.2 site site) ↔ opposed (t.1.2 site site) := by
  let u := Word.cons (TurnWriter.writer site) query
  have collapse (r z : Room) (h : Executes step v r z) :
      InClass C gTwo r ⟨both,v.append u⟩ ↔ ¬ opposed (z.1.2 site site) := by
    rw [Close124.fitsAfter C v h,free,Finset.empty_union]
    exact againTest C hc z
  exact not_iff_not.mp ((collapse x s a).symm.trans
    ((sameAt C eq (v.append u)).trans (collapse y t b)))

/-- A zero-key comparison word is rebuilt from the first history. It is run
from both earlier rooms. No charge is removed from either actual history. -/
theorem oneClassAnswer (C : NNReal) (hc : 1 ≤ C)
    (u v : Word Fr gTwo gTwo) {x y s t : Room}
    (eq : Return.cls C x = Return.cls C y)
    (i j k l : Bool) (a : Executes step u x s) (b : Executes step v y t)
    (es : Return.cls C s = Return.cls C (cross i j))
    (et : Return.cls C t = Return.cls C (cross k l)) :
    (i = j ↔ k = l) := by
  obtain ⟨empty,left,right⟩ := edges C hc i j es
  obtain ⟨n,m,lx,rx,phase,probe,free,go⟩ := recover u a empty left right
  obtain ⟨r,d,l',r',_,answer⟩ := earlier C hc _ b _ _ et
  obtain ⟨ly,ry⟩ := sameEdges C hc eq lx rx
  obtain ⟨z,ex,hz⟩ := go x
  obtain ⟨w,ey,hw⟩ := go y
  have compare := commonProbe C hc eq probe free ex ey
  rw [hz,hw] at compare
  rw [← uniqueEdge ly l',← uniqueEdge ry r'] at answer
  exact (matching C hc i j es).symm.trans
    ((phaseOpposed phase).trans (compare.trans answer))

end Seeker.Source242
