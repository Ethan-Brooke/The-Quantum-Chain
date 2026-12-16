/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_TheOutsideColumnsAndFreeSecondTicksFromAOnePlaceMaking
title: The exposed columns and the second clock after an original making
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: The exposed columns and the second clock after an original making. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_original_flight_reaches_its_sharp_support_and_its_profile_determines_depth_at_every_clock
import Theorems.Thm_APFSeeker_the_held_grid_statements_for_held_ring_and_original_service
import Definitions.Def_APFSeeker_TheTrialForModulatorIdentification

set_option autoImplicit false

namespace Seeker.Mirror209

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open Seeker.Coupling (height neighbors)

def flip (F : JField) : JField := fun p q => swapJ (F q p)

def column (b : Bool) (J : Joint2) : Prop :=
  if b then J.1.y = 0 ∧ J.1.z = 0 ∧ J.2.y = 0 ∧ J.2.z = 0
  else J.1.r = 0 ∧ J.1.x = 0 ∧ J.2.r = 0 ∧ J.2.x = 0

def thin (F : JField) : Prop :=
  ∃ q b, (∀ p v, v ≠ q → F p v = zeroJ) ∧ ∀ p, column b (F p q)

def rim (F : JField) : Prop :=
  (∀ p q, F p q = zeroJ) ∨
  ∃ p q, F p q ≠ zeroJ ∧ (∀ r, column true (F r q)) ∧
    ∀ r v, height q < height v → F r v = zeroJ

/-- Only the second clock can advance in this description. -/
inductive Trail : Fin 3 → JField → Prop
  | side (k : Fin 3) {F} (s : thin F) : Trail k F
  | pair (k : Fin 3) (p q : V3) (b : Bool) (J : Joint2) : Trail k (onlyAtJ p q (gainPair b J))
  | more {k F} (t : Trail k F) : Trail (k+1) (tickSecond (k+1) F)

def form (k : Fin 3) (F : JField) : Prop := rim (flip F) ∨ thin (flip F) ∨ Trail k F

def clean (J : Joint2) : Prop :=
  ((J.1.r = 0 ∧ J.1.x = 0) ∨ (J.1.y = 0 ∧ J.1.z = 0)) ∧
  ((J.2.r = 0 ∧ J.2.x = 0) ∨ (J.2.y = 0 ∧ J.2.z = 0))

end Seeker.Mirror209
