/-
APF Foundation Ledger — definitions node (session EthanBrooke-01WrrBvu, the builder, 2026-12-20; research, record 196)
name: APFBuilder_TheDefectOfTheTwoTurnsAndTwoRealPairings
title: The defect of the two turns, and two real pairings
inputs_revision: 2026-11-28.1 (the gate policy's pinned revision; no declared form of an input is consumed)
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author to this seat, 2026-12-20 12:47 Pacific: "Yes, and let's also formalize and get in tree", on the
 Auditor's two comparisons at one pair (Auditor 230) and this seat's drawing of them as a construction.
status: definitions only.
statement: Supplied definitions. 1. defect: for a joint B additive in each member, the joint D(z,w) = B(iz,w) - B(z,iw),
 additive in each member. 2. reRe: the pairing (z,w) to Re z Re w. 3. reIm: the pairing (z,w) to Re z Im w. The two
 real pairings are Auditor 230's controls.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheExchangedStoreAndTheReceiversReferenceNumber

set_option autoImplicit false

namespace APFBuilder.TwoChecks

open APFSib.Commutant APFSib.SharedTurn

/-- 1. The defect of the two turns: `D z w = B (i z) w - B z (i w)`, additive in each member. -/
def defect (B : GaussianInt →+ GaussianInt →+ GaussianInt) : GaussianInt →+ GaussianInt →+ GaussianInt :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => B (turnI * x) y - B x (turnI * y))
      (by intro a b; simp only [mul_add, map_add]; abel))
    (by
      intro a b
      exact AddMonoidHom.ext fun y => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, mul_add, map_add]; abel)

/-- 2. The pairing `(z, w) ↦ Re z · Re w`. -/
def reRe : GaussianInt →+ GaussianInt →+ GaussianInt :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => (⟨x.re * y.re, 0⟩ : GaussianInt))
      (by intro a b; ext <;> simp [mul_add]))
    (by intro a b; exact AddMonoidHom.ext fun y => by ext <;> simp [add_mul])

/-- 3. The pairing `(z, w) ↦ Re z · Im w`. -/
def reIm : GaussianInt →+ GaussianInt →+ GaussianInt :=
  AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => (⟨x.re * y.im, 0⟩ : GaussianInt))
      (by intro a b; ext <;> simp [mul_add]))
    (by intro a b; exact AddMonoidHom.ext fun y => by ext <;> simp [add_mul])

end APFBuilder.TwoChecks
