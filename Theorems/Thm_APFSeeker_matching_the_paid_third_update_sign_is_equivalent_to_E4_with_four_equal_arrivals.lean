/-
APF Foundation Ledger — private research, Seeker 185
name: APFSeeker_matching_the_paid_third_update_sign_is_equivalent_to_E4_with_four_equal_arrivals
title: Matching the paid third-update sign is equivalent to E4 and four equal arrivals
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The original two-leg trial, the fixed second-sign convention of row 1541 and the proved binary classification.
statement: At the actual rising cut both offered polarities cost the original keys. Only the low one runs. For oriented binary eight-mark candidates in the specified phase, agreement on admission there is equivalent to E4 with uniform first arrivals.
-/
import Theorems.Thm_APFSeeker_the_same_receiver_tests_a_rise_and_a_fall_on_three_keys
import Theorems.Thm_APFSeeker_the_second_sign_on_update_three_detects_equal_first_arrivals

set_option autoImplicit false

namespace Seeker.Time185
open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Interface149 (Phase input eight)
open Seeker.Split150 (pre tick)
open Seeker.Timed150 (j)
open Seeker.Trace150 (cut expected)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Prepare150 (knocks reached atPhase)
open Seeker.Knock132 (after)
open Seeker.Return (satisfies)
open APFPaper5.K1.SideAndRing (held knock)

open APFOne.TurnWriter
open APFSib.EightMarks (Net inputAt run Halves ReadByTwo QuarterTurns HalfTurn relabelNet e4Net)

/-- The matched positive read at three has an admitted prefix. The other polarity
    fails at the very same cut with the same formal keys. -/
theorem atThree (C : NNReal) (hr : Respects C) (b : Bool) (k : Fin 2)
    (s : Room) (w : LocalWord) (test : Tested k s 0)
    (yes : Complete C hr b (w.append (ask k 0 false)) (cut k s 3))
    (stem : Executes step w (launch b) (cut k s 3)) (paid : charge w = keys) (v : Bool) :
    charge (w.append (ask k 0 v)) = keys ∧
    (InClass C gTwo (launch b) ⟨gTwo,w.append (ask k 0 v)⟩ ↔ v = false) := by
  constructor
  · rw [charge_append,paid]
    exact Finset.union_eq_left.mpr (Tap150.calibratedCost _ _ _)
  · constructor
    · intro adm
      obtain ⟨y,go⟩ := adm.1
      obtain ⟨x,hx,read⟩ := (executes_append step w (ask k 0 v) (launch b) y).mp go
      have eq := Trial150.sameEnd hx stem
      subst x
      exact ((test.2.2.2.2.2.1 v y).mp read).1
    · rintro rfl
      exact yes.2.1

/-- The record-205 sign convention determines the named output for this test.
    Representing just these two offers of the reached receiver has an exact consequence. -/
theorem transfer (C : NNReal) (b : Bool) (k : Fin 2) (w : LocalWord)
    (ans : ∀ v, InClass C gTwo (launch b) ⟨gTwo,w.append (ask k 0 v)⟩ ↔ v = false)
    (net : Net 8) (hc : Force184.binary net) (h : Fin 4 → Fin 8 → Bool)
    (p q : Fin 8) (z : Fin 4 → ℤ × ℤ)
    (turn : ∀ c : Fin 4, z (c+1) = (-(z c).2,(z c).1))
    (hx : 0 < (z 0).1) (hy : (z 0).2 < 0)
    (hp : ∀ c, h c p = decide (0 < (z c).1)) (hq : ∀ c, h c q = decide (0 < (z c).2))
    (fixed : ∀ c, APFSib.EightMarks.step net (inputAt c) (h c) = h c)
    (reach : ∀ c, ∃ t, run net (inputAt (c+1)) (h c) t = h (c+1))
    (symm : HalfTurn net h) :
    (∀ v, InClass C gTwo (launch b) ⟨gTwo,w.append (ask k 0 v)⟩ ↔
        run net true (h 0) 3 q = v) ↔
    (∃ τ : Equiv.Perm (Fin 8), relabelNet τ net = e4Net) ∧
      ∀ c t, run net (inputAt (c+1)) (h c) t = h (c+1) ↔ 4 ≤ t := by
  obtain ⟨read,quarter,half⟩ :=
    APFOne.TheRingsConditions.marks_reading_the_signs_of_the_two_parts_give_B_Q_and_the_halving_mark
      h p q z turn ⟨ne_of_gt hx,ne_of_lt hy⟩ hp hq
  have zero : h 0 q = false := by rw [hq]; exact decide_eq_false (by omega)
  have z1 : z 1 = (-(z 0).2,(z 0).1) := turn 0
  have z2 : z 2 = (-(z 1).2,(z 1).1) := turn 1
  have one : h 1 q = true := by rw [hq,z1]; exact decide_eq_true hx
  have two : h 2 q = true := by
    rw [hq,z2,z1]
    exact decide_eq_true (neg_pos.mpr hy)
  have a : Halves net h := ⟨fixed,reach,p,half⟩
  rw [← gateIff net hc h p q a read quarter symm zero one two]
  constructor
  · intro fit
    exact (fit false).mp ((ans false).mpr rfl)
  · intro e v
    rw [ans,e]
    exact eq_comm

/-- The same prepared count works for either named launch. The observed cut is a
    prefix of the completed pair, with positive executable tests at both polarities
    on successive updates and no extra charged address. -/
theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (k : Fin 2) :
    ∃ n : Fin 4, ∀ b : Bool,
      let s := reached k n.val home
      let w := (startLeg k n.val).append (third k)
      HeldGrid138.OriginalRun C hr b k ∧
      Tested k s 0 ∧ Tested k (after k s) 1 ∧
      (∀ v, charge (w.append (ask k 0 v)) = keys ∧
        (InClass C gTwo (launch b) ⟨gTwo,w.append (ask k 0 v)⟩ ↔ v = false)) ∧
      Complete C hr b (pairTrial k n.val) (after k (after k s)) := by
  obtain ⟨n,all⟩ := named C hc hr k
  refine ⟨n,?_⟩
  intro b
  obtain ⟨originalRun,prep,t0,t1,_,_,read3,_,_,done⟩ := all b
  have go := (executes_append step _ _ _ _).mpr ⟨_,prep.1,t0.2.1⟩
  have paid : charge ((startLeg k n.val).append (third k)) = keys := by
    rw [charge_append,prep.2.2.2.1,Finset.union_eq_left.mpr (thirdCost k)]
  exact ⟨originalRun,t0,t1,atThree C hr b k _ _ t0 read3 go paid,done⟩

end Seeker.Time185
