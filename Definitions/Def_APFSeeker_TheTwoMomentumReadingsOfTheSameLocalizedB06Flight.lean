/-
APF Foundation Ledger — private research, Seeker 213
name: APFSeeker_TheTwoMomentumReadingsOfTheSameLocalizedB06Flight
title: Two Fourier readings of both components at a common momentum and its simultaneous quarter shift
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Builder 757 and 760, Sib 510, Seeker 209 and 212.
statement: Two Fourier readings of both components at a common momentum and its simultaneous quarter shift. All physical claims concern the given original service and the specified field reading.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_old_center_and_the_other_sites_reinforce_while_two_live_inputs_cancel_in_the_neighboring_entry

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

abbrev Momentum := ℂ × ℂ × ℂ
abbrev Packet := V3 → C2

def shifted (a : Momentum) : Momentum :=
  (a.1 + (Real.pi : ℂ)/2, a.2.1 + (Real.pi : ℂ)/2, a.2.2 + (Real.pi : ℂ)/2)
def reflected (a : Momentum) : Momentum := (a.1,a.2.1,-a.2.2)
def ph (a : Momentum) (p : V3) : ℂ := Complex.exp (-(I * phaseAt a p))
def reading (a : Momentum) (F : Packet) : C2 :=
  (∑' p, ph a p * (F p).1, ∑' p, ph a p * (F p).2)
def bounded (F : Packet) : Prop := ∃ S : Finset V3, ∀ p, p ∉ S → F p = 0
def stripe (j : ℕ) (F : Packet) : Prop :=
  ∀ p, height p % 2 ≠ (j:ℤ) % 2 → F p = 0
def factor : ℂ := 2 + 2*I
def parityUnit (j : ℕ) : ℂ := if j % 2 = 0 then 1 else I
def otherUnit (j : ℕ) : ℂ := if j % 2 = 0 then 1 else -I
def turnAt (c d : ℂ) (F : Packet) : Packet := fun p => spin c d p (F p)
def couple (c d h : ℂ) (v w : C2) : C2 :=
  (c*v.1 + I*d*h*w.2,c*v.2 + I*d*h*w.1)
def rowAt (r : Room) (u : Bool) : Packet :=
  fun p => toC (selectRow u (r.1.2 site p))
def actual (u : Bool) (n : ℕ) := rowAt (room101 n served) u
def cleanRound (a : Momentum) (v : C2) := factor⁻¹ • symb a v
def forward (k : Fin 3) : V3 ≃ V3 where
  toFun := ahead k
  invFun := behind k
  left_inv p := by fin_cases k <;> simp [behind,ahead]
  right_inv p := by fin_cases k <;> simp [behind,ahead]
end

end Seeker.Hands213
