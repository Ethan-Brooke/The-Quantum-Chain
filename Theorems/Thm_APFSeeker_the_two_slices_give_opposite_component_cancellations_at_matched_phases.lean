/-
APF Foundation Ledger — private research, Seeker 218
name: APFSeeker_the_two_slices_give_opposite_component_cancellations_at_matched_phases
title: Two upper contributions reinforce while the two lower contributions cancel on each matched slice
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 2 Foundational Gauge Program v2.14, Seeker 097, 215 to 217 and Sib 523.
statement: Two upper contributions reinforce while the two lower contributions cancel on each matched slice. The links are supplied at launch in the existing quarter-turn interpretation.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheNineCorrectionsToTheMovingRow

set_option autoImplicit false

namespace Seeker.Next218
open Seeker.Link217
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond)
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.LoadedInlet (fly)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete home)
open Seeker.Domain089 (context89 serveThenSettle89)
open Seeker.Prepare150 (atPhase reached knocks nextPhase)
open Seeker.Lineage091 (move91 flightWord91)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213 Seeker.Scope214
open Seeker.Return215 APFSib.MirrorNode
open Complex Matrix
open scoped ComplexConjugate
open Seeker.Mark216
open APFOne.Quarter (LinksQ StQ actQO runsQO stepQO InClassQO)
open APFOne.TurnWriter (writer writeServe)
open APFPaper6.TwoWaysGrid (onlyAtJ gainPair)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFSib.Links (tickSecondThrough tickThrough trueFrom iPow iTurn)
open Seeker.Coupling (put cutQ twiceQ passage trial motion)
open Seeker.Derivation (flat flatFinish flatWrite sameWord)
open Seeker.Pair083 (named83)
open Seeker.Return (satisfies)
noncomputable section

open APFOne.TurnWriter (pairKey)

theorem addSums (a : Momentum) {F G : Packet} {v w : C2}
    (x : HasSum (fun q => ph a q * (F q).1) v.1 ∧ HasSum (fun q => ph a q * (F q).2) v.2)
    (y : HasSum (fun q => ph a q * (G q).1) w.1 ∧ HasSum (fun q => ph a q * (G q).2) w.2) :
    HasSum (fun q => ph a q * ((F + G) q).1) (v + w).1 ∧
    HasSum (fun q => ph a q * ((F + G) q).2) (v + w).2 :=
  ⟨(x.1.add y.1).congr_fun (by intro q; simp [mul_add]),
    (x.2.add y.2).congr_fun (by intro q; simp [mul_add])⟩

theorem oneSite (a : Momentum) (p : V3) (x : C2) :
    HasSum (fun q => ph a q * (spot p x q).1) (ph a p • x).1 ∧
    HasSum (fun q => ph a q * (spot p x q).2) (ph a p • x).2 := single a p x

theorem oneSlice (a : Momentum) (z : ℤ) (c v : ℂ)
    (h : ph a ⟨2,0,z⟩ = v ∧ ph a ⟨0,-2,z⟩ = v ∧ ph a ⟨0,0,z⟩ = ph a ⟨-2,2,z⟩) :
    HasSum (fun q => ph a q * (sliceAt z c q).1) ((v*(16*I),0) : C2).1 ∧
    HasSum (fun q => ph a q * (sliceAt z c q).2) ((v*(16*I),0) : C2).2 := by
  have t := addSums a
    (addSums a (oneSite a ⟨2,0,z⟩ (8*I,0)) (oneSite a ⟨0,-2,z⟩ (8*I,0)))
    (addSums a (oneSite a ⟨0,0,z⟩ (0,c)) (oneSite a ⟨-2,2,z⟩ (0,-c)))
  simp only [h.1,h.2.1,h.2.2,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_zero,mul_neg,add_neg_cancel,add_zero] at t
  rw [show v * (8*I) + v * (8*I) = v * (16*I) from by ring] at t
  exact t

theorem phases (a : Momentum) (ha : a = mode ∨ a = shifted mode) (b : Bool) :
    let z : ℤ := if b then 2 else -2
    ph a ⟨2,0,z⟩ = ph mode (lowOut b) ∧ ph a ⟨0,-2,z⟩ = ph mode (lowOut b) ∧
    ph a ⟨0,0,z⟩ = ph a ⟨-2,2,z⟩ := by
  rcases ha with rfl|rfl
  · cases b <;> simp [ph,phaseAt,mode,lowOut]
  · cases b <;> simp only [phaseJump] <;>
      norm_num [Coupling.height,lowOut,Complex.I_pow_four,show ∀ p : V3,
        ph mode p = Complex.exp (-(I * (theta * (p.z:ℂ)))) from
          by intro p; simp [ph,phaseAt,mode]]

end

end Seeker.Next218
