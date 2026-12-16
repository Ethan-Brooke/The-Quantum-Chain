/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_one_output_cannot_repeat_and_separate_the_same_pair_of_momentum_readings
title: Fixed injective registrations cannot meet both repeat and sign reversal of the shared output even for nonlinear labels
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: Fixed injective registrations cannot meet both repeat and sign reversal of the shared output even for nonlinear labels. The original supplied trial and the tested observation are fixed. No general encoding claim.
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

theorem conflict (v w x y : Hand) (labels next : Hand → Hand)
    (a b : ℂ) (ha : a ≠ 0) (live : v ≠ 0) (pair : w = v ∨ w = -v)
    (hi : Function.Injective labels) (ho : Function.Injective next)
    (l : x = a • v + b • labels w) (r : y = a • (-w) + b • labels w)
    (s : next x = b • v + a • labels v) (t : next y = b • v + a • labels w) : False := by
  rcases pair with e|e
  · rw [e] at t
    have eq := ho (s.trans t.symm)
    rw [l,r,e] at eq
    exact live (neg_eq_self.mp (smul_right_injective Hand ha (add_right_cancel eq).symm))
  · have eq : y = x := by rw [r,l,e,neg_neg]
    rw [eq] at t
    have p := hi (smul_right_injective Hand ha (add_left_cancel (t.symm.trans s)))
    exact live (neg_eq_self.mp (e.symm.trans p))

theorem halves (F G : Packet) (source dest : Hand → Hand) (gain : ℂ) (μ s : ℝ)
    (p : ℝ × ℝ × ℝ) (a : Momentum) (eq : kC s p = a) (h : fits F G source dest gain μ s p) :
    let x := readAt F a
    let y := source (readAt F (shifted a))
    let c := gain * Complex.cos ((s:ℂ) * μ)
    let d := gain * (I * Complex.sin ((s:ℂ) * μ))
    readAt G a = c • (roundM a *ᵥ x) + d • y ∧
    dest (readAt G (shifted a)) = d • x + c • (roundBackM a *ᵥ y) := by
  unfold fits diracRound at h
  rw [eq,fromBlocks_mulVec] at h
  have t : (Sum.elim (readAt F a) (source (readAt F (shifted a)))) ∘ Sum.inl = readAt F a := rfl
  have w : (Sum.elim (readAt F a) (source (readAt F (shifted a)))) ∘ Sum.inr =
      source (readAt F (shifted a)) := rfl
  unfold reportAt at h
  rw [t,w,smul_mulVec,smul_mulVec,smul_mulVec,smul_mulVec,one_mulVec,one_mulVec] at h
  dsimp only
  constructor
  · rw [← smul_smul gain,← smul_smul gain,← smul_add]
    exact funext fun j => congrFun h (Sum.inl j)
  · rw [← smul_smul gain,← smul_smul gain,← smul_add]
    exact funext fun j => congrFun h (Sum.inr j)
end

end Seeker.Scope214
