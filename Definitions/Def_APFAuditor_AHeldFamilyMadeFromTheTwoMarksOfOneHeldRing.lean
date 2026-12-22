/-
name: APFAuditor_AHeldFamilyMadeFromTheTwoMarksOfOneHeldRing
title: A held family made from the two marks of one held ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 262 and 263, Closet branches auditor/262-e18ec1de and auditor/263-d26e65bc, 21 December 2026; private
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 1. advance: one knock of a family. arm: two knocks if a mark is drawn. sign: the mark as a sign.
 2. delay, offer, family: the second family counted with the sign of cell 3, beside the second family one knock on (or
    three) counted with the sign of cell 7. view: the number, or the number mirrored.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_WhatTheOneHoldsCarriedAcrossTheOthersOwnHeldRing

set_option autoImplicit false

namespace Auditor262

open APFOccupant.AnyRings APFPaper5.K1.SideAndRing Auditor259

open APFOne.TheFamilyOnTheRing

def advance (s : FamilyN 1) := s.map knockCtx

def arm (b : Bool) (s : FamilyN 1) := if b then advance (advance s) else s

def sign (b : Bool) : G := if b then -1 else 1

/-- Run one actual knock or three on the second branch. The two
    contributions are counted as alternatives from the same input. -/
def delay (late : Bool) (s : FamilyN 1) :=
  if late then advance (advance (advance s)) else advance s

def offer (late : Bool) (c : CtxN 1) (s : FamilyN 1) : FamilyN 1 :=
  arm ((c 0).2 3) s ++ arm ((c 0).2 7) (delay late s)

def family (late : Bool) (t s : FamilyN 1) := t.flatMap fun c => offer late c s

def view (late : Bool) (x : G) : G := if late then star x else x

end Auditor262
