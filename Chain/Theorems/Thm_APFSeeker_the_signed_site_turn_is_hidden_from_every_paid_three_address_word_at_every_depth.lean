/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_the_signed_site_turn_is_hidden_from_every_paid_three_address_word_at_every_depth
title: A single integer site insertion agrees with the entire three-key receiver test family at every aligned cut and after a further free round
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: A single integer site insertion agrees with the entire three-key receiver test family at every aligned cut and after a further free round. The original supplied trial and the tested observation are fixed. No general encoding claim.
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

open APFOne.LoadedInlet (fly)
open APFOne.CornerScalar (field)
open Seeker.Lineage091 (move91)

theorem supportStep (F : JField)
    (prev : ∀ p q : V3, (q.y + q.z) % 2 ≠ 0 → F p q = zeroJ) :
    ∀ p q : V3, (q.y + q.z) % 2 ≠ 0 → fly F p q = zeroJ := by
  intro p q e
  have none (r : V3) (n : (r.y + r.z) % 2 ≠ 0) :
      tickSecond 2 (tickSecond 1 F) p r = zeroJ := by
    have a := prev p (behind 1 (behind 2 r)) (by simp [behind]; omega)
    have b := prev p (ahead 1 (behind 2 r)) (by simp [ahead,behind]; omega)
    have c := prev p (behind 1 (ahead 2 r)) (by simp [ahead,behind]; omega)
    have d := prev p (ahead 1 (ahead 2 r)) (by simp [ahead]; omega)
    simp [tickSecond,tickField,relay,a,b,c,d,zeroJ]
  have a := none (behind 0 q) e
  have b := none (ahead 0 q) e
  have last (G : JField) (x : G p (behind 0 q) = zeroJ) (y : G p (ahead 0 q) = zeroJ) :
      tickSecond 0 G p q = zeroJ := by simp [tickSecond,tickField,relay,x,y,zeroJ]
  exact last _ a b

theorem forwardStep (n : ℕ) : endpoint (n+1) = move91 (endpoint n) := by
  unfold endpoint room101
  rw [Function.iterate_succ_apply']
  rfl

theorem invariant (n : ℕ) :
    let F := (endpoint n).1.2
    reflect (0,0) F = field (-1,0) F ∧
    ∀ p q : V3, (q.y + q.z) % 2 ≠ 0 → F p q = zeroJ := by
  induction n with
  | zero =>
    change reflect (0,0) served.1.2 = field (-1,0) served.1.2 ∧
      ∀ p q : V3, (q.y + q.z) % 2 ≠ 0 → served.1.2 p q = zeroJ
    rw [ground]
    refine ⟨skewStart,?_⟩
    intro p q h
    have k : q ≠ site := by intro e; subst q; exact h rfl
    simp [impulse,onlyAtJ,k]
  | succ n ih =>
    rw [forwardStep]
    exact ⟨skewFlight _ ih.1,supportStep _ ih.2⟩

theorem across (n : ℕ) (c d : ℤ) :
    matchRoom (c,0) (g := gTwo) (signed c d (endpoint n)) (endpoint n) :=
  ⟨rfl,rfl,extra d (endpoint n).1.2,evenPiece _ d (invariant n).1 (invariant n).2,rfl⟩

theorem allOld (n : ℕ) (c d : ℤ) (nc : c ≠ 0) :
    inView (signed c d (endpoint n)) (endpoint n) ∧
    inView (move91 (signed c d (endpoint n))) (endpoint (n+1)) := by
  rw [forwardStep]
  exact ⟨agreement nc (across n c d),agreement nc (liftThree (across n c d))⟩
end

end Seeker.Scope214
