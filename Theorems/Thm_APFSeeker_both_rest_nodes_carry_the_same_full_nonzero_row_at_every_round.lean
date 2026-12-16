/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_both_rest_nodes_carry_the_same_full_nonzero_row_at_every_round
title: The two rest readings are the same nonzero spinor even when one moving component is absent
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: The two rest readings are the same nonzero spinor even when one moving component is absent. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_fourier_values_of_each_reached_row_are_the_walk_and_its_opposite_hand

set_option autoImplicit false

namespace Seeker.Hands213
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.MarkGrid (ahead behind)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Mirror209
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Relay212
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

theorem vecInject (x y : C2) (h : toVec x = toVec y) : x = y :=
  Prod.ext (congrFun h 0) (congrFun h 1)

theorem vecScale (a : ℂ) (x : C2) : toVec (a • x) = a • toVec x := by
  funext i; fin_cases i <;> rfl

theorem atRest (a : Momentum) (ha : roundM a = 1) (u : Bool) (n : ℕ) :
    reading a (actual u n) = factor^n • loadRow u := by
  induction n with
  | zero => simp [readLaunch]
  | succ n ih =>
    apply vecInject
    rw [(bothHands a u n).1,ha,Matrix.one_mulVec,ih,pow_succ',mul_smul]
    simp only [vecScale]

theorem twoRest (u : Bool) (n : ℕ) :
    reading 0 (actual u n) = factor^n • loadRow u ∧
    reading (shifted 0) (actual u n) = factor^n • loadRow u := by
  obtain ⟨e,g⟩ := the_round_is_one_at_no_momentum_and_at_a_quarter_turn_in_every_axis
  have h : roundM (shifted 0) = 1 := by simpa [shifted] using g
  exact ⟨atRest 0 e _ _,atRest _ h _ _⟩

theorem basisReading (u : Bool) (n : ℕ) :
    let v := reading 0 (actual u n)
    let w := reading (shifted 0) (actual u n)
    v = w ∧ v ≠ 0 ∧ w ≠ 0 ∧
    (if u then v.1 = 0 ∧ v.2 ≠ 0 else v.2 = 0 ∧ v.1 ≠ 0) := by
  have e := twoRest u n
  refine ⟨e.1.trans e.2.symm,carried _ _ _,carried _ _ _,?_⟩
  cases u <;> simp [(twoRest _ _).1,loadRow,selectRow,origin,toC,gainLive]

theorem noSplit (f g : ℂ → C2) (hf : f 0 = 0) (hg : g 0 = 0) (u : Bool) (n : ℕ) :
    let v := reading 0 (actual u n)
    let w := reading (shifted 0) (actual u n)
    ¬ ((f v.1 = v ∧ g v.2 = w) ∨ (f v.1 = w ∧ g v.2 = v)) := by
  obtain ⟨e,a,b,h⟩ := basisReading u n
  dsimp only
  rw [← e]
  rintro (⟨i,j⟩|⟨i,j⟩) <;> split at h
  all_goals first | exact a (i.symm.trans ((congrArg f h.1).trans hf)) |
    exact a (j.symm.trans ((congrArg g h.1).trans hg))

theorem noCellSplit (a : Momentum) (f g : ℂ → C2) (hf : f 0 = 0) (hg : g 0 = 0)
    (u : Bool) (k : ℕ) :
    let F := actual u (index k)
    let x := F (station k)
    ¬ ((f x.1 = reading a F ∧ g x.2 = reading (shifted a) F) ∨
       (f x.1 = reading (shifted a) F ∧ g x.2 = reading a F)) := by
  have z : (actual u (index k) (station k)).1 = 0 ∨
      (actual u (index k) (station k)).2 = 0 := by
    change (fromRow u k (station k)).1 = 0 ∨ (fromRow u k (station k)).2 = 0
    rw [allAt]
    by_cases t : k % 2 = 0 <;> cases u <;>
      simp [axis,t,loadRow,toC,origin,selectRow]
  dsimp only
  rintro (⟨i,j⟩|⟨i,j⟩) <;> rcases z with r|r
  all_goals first | exact carried _ _ _ (i.symm.trans ((congrArg f r).trans hf)) |
    exact carried _ _ _ (j.symm.trans ((congrArg g r).trans hg))
end

end Seeker.Hands213
