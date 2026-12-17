/-
APF Foundation Ledger — private research, Seeker 212
name: APFSeeker_the_center_alone_does_not_close_and_distinct_incoming_fields_can_agree_on_the_whole_observed_line
title: Exact two-place ambiguity and a missing-neighbour counterexample on the class of mathematical launch fields
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Before117, Sib 510 and Seeker 209–211. Original APFOne fragment semantics.
statement: Exact two-place ambiguity and a missing-neighbour counterexample on the class of mathematical launch fields. Scope is the stated mathematics or the named original supplied-world readings and priced words.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_line_rule_transports_through_arbitrary_finite_sums_of_translated_inputs

set_option autoImplicit false
namespace Seeker.Relay212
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
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Orbit101 (room101 laps101 lapRun101 lapCharge101)
open Seeker.Trial150 (launch Complete)
open Seeker.Return (satisfies)
open Seeker.Before117 (mirror reflectAt)
open Seeker.Lineage091 (move91 flightWord91)
open Complex
open Seeker.Relay211 (seed)
noncomputable section

theorem splitWays (a b : ℂ) (k : ℕ) (t : ℤ) :
    observe (pair (a,0) (b,0)) k t = observe (start (a,b)) k t := by
  rw [pair,addRead,slideRead,lineFormula,lineFormula,lineFormula]
  apply Prod.ext <;> simp [response] <;> ring

theorem different (a b : ℂ) (hb : b ≠ 0) : pair (a,0) (b,0) ≠ start (a,b) := by
  intro h
  have e := congrFun h site
  simp [pair,translate,start,site,V3.ext_iff] at e
  exact hb e.symm

theorem displaced (b : ℂ) :
    observe (translate (-1) (start (0,b))) 0 0 = (0,0) ∧
    observe (translate (-1) (start (0,b))) 1 0 = (-6*b,0) := by
  rw [slideRead,slideRead,lineFormula,lineFormula]
  norm_num [response,weight,countLine,march,Nat.choose,I_sq]

theorem noCenter (v : C2) (b : ℂ) (hne : b ≠ 0) :
    observe (pair v (0,b)) 0 0 = observe (start v) 0 0 ∧
    observe (pair v (0,b)) 1 0 ≠ observe (start v) 1 0 ∧
    closedLine (pair v (0,b)) := by
  refine ⟨?_,?_,sumLaw _ _ (pointLaw v) (shiftedLaw _ _)⟩
  · rw [pair,addRead,(displaced b).1]
    exact add_zero _
  rw [pair,addRead,(displaced b).2]
  intro h
  have a := congrArg Prod.fst (add_left_cancel (h.trans (add_zero _).symm))
  simp [hne] at a

theorem noFixedRawStep :
    ¬ ∃ T : C2 → C2, (∀ x, T ((-6:ℂ) • x) = (-6:ℂ) • T x) ∧
      T (toC origin.1) = measured true 0 0 ∧ T (measured true 1 0) = measured true 2 0 := by
  rintro ⟨T,c,h,g⟩
  have a (k : ℕ) : measured true k 0 = strength k • axis k (toC origin.1) := by
    unfold measured land
    rw [alongRow]
    exact leadingPair _ _
  rw [a] at h
  rw [a,a] at g
  have e : strength 1 • axis 1 (toC origin.1) = (-6:ℂ) • toC origin.1 := by
    norm_num [strength,axis,Nat.choose,I_sq]
  rw [e,c,h] at g
  have q := congrArg Prod.fst g
  norm_num [strength,axis,Nat.choose,toC,origin,smul_eq_mul,I_sq] at q
  have v := congrArg Complex.re q
  norm_num [I_pow_three] at v
end

end Seeker.Relay212
