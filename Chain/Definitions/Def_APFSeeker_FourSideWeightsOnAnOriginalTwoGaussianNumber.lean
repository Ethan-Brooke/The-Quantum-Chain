/-
APF Foundation Ledger — private research, Seeker 221
name: APFSeeker_FourSideWeightsOnAnOriginalTwoGaussianNumber
title: A scalar test of a proposed K5 action using only numbers on the input side
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 5 v2.31 and Supplement v7.33, rows 1588, 1660, 2273 and 2277, Builder 484.
statement: A scalar test of a proposed K5 action using only numbers on the input side. The scope is the indicated typed action and observation family.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFTwoG_the_turn_the_making_and_the_knock_read_in_complex_numbers_on_the_two_gaussian_number

set_option autoImplicit false

namespace Seeker.Read221

open APFTwoG APFOne.Choi APFSib.Place APFSib.KFiveTarget Matrix Complex
open APFTwoG.MarkWorld (relay partOn)

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev Op := M →ₗ[ℂ] M

/-- The first and second side weights at a number, expressed in the scalar
type of the corner. The arguments are two whole Gaussian numbers. -/
def wt (q : NumG) (j : Fin 2) : ℂ :=
  if j = 0 then ((q.r ^ 2 + q.x ^ 2 : ℤ) : ℂ) else ((q.y ^ 2 + q.z ^ 2 : ℤ) : ℂ)

/-- Four scalar checks. No state outer product appears in this specification. -/
def Matches (X : M) (q : NumG) : Prop :=
  X 0 0 = wt q 0 ∧ X 1 1 = wt q 1 ∧
  conjL relayM X 0 0 = wt (relay q) 0 ∧
  conjL relayM (conjL relayM X) 0 0 = wt (relay (relay q)) 0

/-- Four literal numerical settings, without arbitrary complex inputs. -/
def probes : Set NumG :=
  {⟨1,0,0,0⟩, ⟨0,0,1,0⟩, ⟨1,0,1,0⟩, ⟨1,0,0,1⟩}

def turns (q : NumG) : NumG := ⟨-q.x,q.r,-q.z,q.y⟩

/-- Require agreement only on four preparations and their outgoing data. -/
def Fits (f : NumG → NumG) (Φ : Op) : Prop :=
  ∀ q ∈ probes, ∀ X, Matches X q → Matches (Φ X) (f q)

def moves : Set Op := {Φ | Fits relay Φ ∨ Fits turns Φ}

end Seeker.Read221
