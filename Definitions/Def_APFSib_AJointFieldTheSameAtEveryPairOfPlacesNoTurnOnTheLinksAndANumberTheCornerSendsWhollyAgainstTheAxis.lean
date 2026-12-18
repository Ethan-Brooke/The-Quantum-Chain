/-
APF Foundation Ledger — definition node DRAFT (Sib, 2026-12-17; not gated, not reviewed)
name: APFSib_AJointFieldTheSameAtEveryPairOfPlacesNoTurnOnTheLinksAndANumberTheCornerSendsWhollyAgainstTheAxis
title: A joint field the same at every pair of places; no turn on the links; and a number the corner sends wholly
 onto the heading against the axis
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-17 20:54: "Yes", to Sib's question "Shall I run that test, and fold the
 correction about paying into the message that reports it?". The test: whether the chain's own tick through a link
 is the transfer Auditor 210 asks for, the joint one step across being what this one becomes.
status: SUPPLIED definitions, this seat's. Nothing is derived from the inputs. The chain's tick is the master's
 (APFSib.Links.tickThrough, tickFirstThrough, tickSecondThrough); the joint field is TwoWaysGrid.JField.
statement: in words.
 1. constField X: the joint field holding the joint X at every pair of places.
 2. noLinks: the link field with no quarter turn on any link.
 3. uAgainst: the number ⟨1, 0, 0, 1⟩, which the corner sends to ⟨0, 0, 2, 0⟩, wholly on the heading against the
    axis.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_ATickThroughLinksAndALocalTurnAtEachPlace

set_option autoImplicit false

namespace APFSib.TheTickAsTheTransfer

open APFPaper6.TurnRule3

/-- 1. The joint field holding `X` at every pair of places. -/
def constField (X : APFPaper6.TwoWays.Joint2) : APFPaper6.TwoWaysGrid.JField := fun _ _ => X

/-- 2. No quarter turn on any link. -/
def noLinks : V3 → ZMod 4 := fun _ => 0

/-- 3. A number the corner sends wholly onto the heading against the axis. -/
def uAgainst : Num4 := ⟨1, 0, 0, 1⟩

end APFSib.TheTickAsTheTransfer
