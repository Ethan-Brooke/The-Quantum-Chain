/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-12-03; not gated, not reviewed)
name: APFSib_K3sHypothesisUnderTheCutAQuarterTurnOnAFaithfulImageAsOneNamedPropositionAndACentralSquareRootOfMinusOne
title: K3's hypothesis under the cut, as one named proposition: a quarter-turn on a faithful image; and the name for an algebra with a central element squaring to minus one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, to Sib, 2026-12-03 06:32 Pacific, on the calls of the TEE_UP page of 06:29: "Yes, proceed as advised."
 Call A's advice was to accept the K3 cut. The builder, MSG_builder_018: state the hypothesis as one named
 proposition, so that Lean can check that the producing theorem concludes exactly it. Paper 5 Supplement v7.33,
 the Held-to-observable descent criterion, lines 2001 to 2025: a faithful unital representation, a quarter-turn
 that commutes with all of the image, and the J-module closure.
status: SUPPLIED. Names only. Nothing here is a world, and nothing here is derived.
statement: in words. QuarterTurnOnAFaithfulImage says of a ring map and an element of its target: the map is
 faithful; the element squares to minus one; it commutes with every element of the image; and its product with
 each element of the image is again in the image. HasCentralSquareRootOfMinusOne says of a ring: it has an
 element that squares to minus one and commutes with every element.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Algebra.Ring.Hom.Defs

set_option autoImplicit false

namespace APFSib.K3Cut

universe u v

/-- K3's hypothesis under the cut: the map is faithful, and the element is a quarter-turn that commutes
with the image and keeps it. -/
def QuarterTurnOnAFaithfulImage {A : Type u} {B : Type v} [Ring A] [Ring B] (π : A →+* B) (J : B) : Prop :=
  Function.Injective π ∧ J * J = -1 ∧ (∀ a : A, J * π a = π a * J) ∧ ∀ a : A, ∃ a' : A, π a' = J * π a

/-- The ring has a central element squaring to minus one. -/
def HasCentralSquareRootOfMinusOne (A : Type u) [Ring A] : Prop :=
  ∃ j : A, j * j = -1 ∧ ∀ a : A, j * a = a * j

end APFSib.K3Cut
