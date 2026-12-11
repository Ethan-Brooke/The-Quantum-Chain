/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvu, the builder, 2026-12-04; not gated, not reviewed)
name: APFPaper10_HeldQuotientsOfPaper10WithItsFactorMapMadePublic
title: Paper 10's held quotients: the operational setoid, completeness, the projection, common agreement, the
 gap readout, and the factor map through a quotient
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author to this seat, 2026-12-04 14:32 Pacific: "Lets reveiw todays progress on k3 and
 the larger quantum route. where does our work fit, and can we start adding it to the tree?". A direction; not a
 ruling. Carried from Paper 10's Lean, copied from the author's computer at __APF Library/Prove2Me/Paper10 on
 2026-12-04 and built unchanged beside the tree by this seat's pass 356 (NOTE of pass 356).
 Paper 10's file Definitions/Def_APFPaper10_HeldQuotients.lean (sha256
 61c38239e7cd8e616a9f5c299141fb1e9ed80536d85dcb61c041d25b91ce738f) and the private def `factor` of its
 Paper10/HeldQuotientsProofs.lean (sha256 1ca6ae2c9f728f11b136694cf779ecd8cc906f63604e13c866e9f0cc5418c8e5).
status: Paper 10's definitions, carried with this header added. The five definitions are as in Paper 10. `factor`
 is Paper 10's private definition with `private` taken off. Nothing else is changed.
statement: in words. (operationalSetoid) two states are alike when every test reads them alike. (Complete) an
 encoding tells two states apart exactly when the setoid does. (projection) the map to the quotient.
 (CommonAgreement) two states never read differently where both read. (gapReadout) a three-state readout with
 a gap. (factor) a map that respects the setoid, passed through the quotient.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Mathlib.Data.Setoid.Basic

set_option autoImplicit false

namespace APFPaper10.HeldQuotients

def operationalSetoid {X T R : Type*} (observe : X → T → R) : Setoid X :=
  Setoid.ker observe

def Complete {X L : Type*} (s : Setoid X) (encode : X → L) : Prop :=
  ∀ x y, encode x = encode y ↔ s.r x y

def projection {X : Type*} (s : Setoid X) : X → Quotient s := Quotient.mk s

def CommonAgreement {X T R : Type*} (observe : X → T → Option R) (x y : X) : Prop :=
  ∀ t a b, observe x t = some a → observe y t = some b → a = b

def gapReadout : Fin 3 → Unit → Option Bool :=
  fun x _ => if x = 0 then some false else if x = 1 then none else some true

/-- Paper 10's factor map, private there, made public here so that the theorem file can use it. -/
def factor {X L : Type*} (s : Setoid X) (encode : X → L)
    (h : ∀ x y, s.r x y → encode x = encode y) : Quotient s → L :=
  Quotient.lift encode h

end APFPaper10.HeldQuotients
