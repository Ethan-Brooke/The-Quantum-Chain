/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_the_four_quarter_samples_of_the_actual_flight_alternate_in_two_pairs
title: At all depths the first two samples agree and the next two agree with a common possible reversal
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: At all depths the first two samples agree and the next two agree with a common possible reversal. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheShiftedPairOfReadingsForTheFixedDiracRound

set_option autoImplicit false
namespace Seeker.Scope214
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

theorem samples (s : ℝ) (hs : s ≠ 0) :
    kC s (sample s 0) = 0 ∧ kC s (sample s 1) = oneNode ∧
    kC s (sample s 2) = twoNode := by
  have nz : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  refine ⟨by simp [kC,sample],?_,?_⟩ <;>
    simp [kC,sample,oneNode,twoNode,shifted]
  all_goals field_simp

theorem forwardNodes :
    roundM 0 = 1 ∧ roundM oneNode = 1 ∧ roundM twoNode = -1 ∧ roundM threeNode = -1 := by
  obtain ⟨a,b⟩ := the_round_is_one_at_no_momentum_and_at_a_quarter_turn_in_every_axis
  obtain ⟨c,d⟩ := the_round_is_minus_one_at_a_half_turn_and_at_three_quarter_turns_in_every_axis
  have e : twoNode = ((Real.pi : ℂ),(Real.pi : ℂ),(Real.pi : ℂ)) := by
    simp [twoNode,oneNode,shifted,add_halves]
  refine ⟨a,?_,?_,?_⟩
  · simpa [oneNode,shifted] using b
  · rw [e]; exact c
  · rw [threeNode,e]; exact d

theorem backNodes : roundBackM 0 = 1 ∧ roundBackM oneNode = 1 := by
  have a := the_round_reversed_undoes_the_round 0
  have b := the_round_reversed_undoes_the_round oneNode
  rw [forwardNodes.1,mul_one] at a
  rw [forwardNodes.2.1,mul_one] at b
  exact ⟨a,b⟩

theorem four (u : Bool) (n : ℕ) :
    let F := actual u n
    readAt F 0 ≠ 0 ∧ readAt F oneNode = readAt F 0 ∧
    readAt F threeNode = readAt F twoNode ∧
    (readAt F twoNode = readAt F 0 ∨ readAt F twoNode = -readAt F 0) := by
  have v (j : ℕ) : readAt (actual u j) 0 ≠ 0 := by
    intro h
    exact carried 0 u j (Prod.ext (congrFun h 0) (congrFun h 1))
  have step (a : Momentum) (j : ℕ) : readAt (actual u (j+1)) a =
      factor • (roundM a *ᵥ readAt (actual u j) a) := (bothHands a u j).1
  induction n with
  | zero => exact ⟨v _,by simp [readAt,readLaunch],by simp [readAt,readLaunch],
      Or.inl (by simp [readAt,readLaunch])⟩
  | succ j ih =>
    obtain ⟨_,x,y,z⟩ := ih
    obtain ⟨r,t,p,q⟩ := forwardNodes
    dsimp only
    refine ⟨v _,?_,?_,?_⟩
    · rw [step,step 0,t,r,x]
    · rw [step,step twoNode,p,q,y]
    · rw [step,step 0,p,r,neg_mulVec,one_mulVec,one_mulVec]
      rcases z with z|z
      · right; rw [z,smul_neg]
      · left; rw [z,neg_neg]
end

end Seeker.Scope214
