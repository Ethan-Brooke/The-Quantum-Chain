/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_ToldApart
title: The statement that a region's distinctions tell its states apart
inputs_revision: 2026-11-14.1
revision_note: a named clause on the author's statement of 2026-11-14 03:12 HST. It is NOT in the inputs at
 revision 2026-11-14.1.
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's statement of 2026-11-14 03:12 HST ("This is next - region's distinctions tell its states
 apart. It's true."). FOUNDATION_INPUTS B01 (a physical state is a class of raw states with one continuation
 profile) and B02 ("A distinction is a finite, enforceable separator of continuation profiles"), unchanged.
standing: a named clause of the K layer, typed so that it can be tested. It is not one of the eight declared
 inputs.
statement: ToldApart Cont reads says: two raw states that every distinction reads alike have the same
 continuation profile. By B01 they are then one physical state.
-/
import Mathlib.Logic.Basic

set_option autoImplicit false
namespace APFB02

/-- States that no distinction tells apart have the same continuation profile. -/
def ToldApart {X Q D : Type*} (Cont : X → Q → Prop) (reads : D → X → Bool) : Prop :=
  ∀ x y : X, (∀ d : D, reads d x = reads d y) → Cont x = Cont y

end APFB02
