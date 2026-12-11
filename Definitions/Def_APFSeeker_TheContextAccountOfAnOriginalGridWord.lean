/-
APF Foundation Ledger — tree candidate, 2026-12-10
name: APFSeeker_TheContextAccountOfAnOriginalGridWord
title: The addresses charged by a word in a specified context
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, original whole-word admission, original grid fragments, Sib 325 item 3.
status: On the stated original grid domain and resource account.
statement: Names the existing original word ledger at a specified reference context.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFOne_TheGridWorldWithTheTieAndTheWorldOfMarksInWordFormJoinedAsOneWorld

set_option autoImplicit false

namespace Seeker.Descent098

open APFPaper1.Continuation APFOne

/-- Retained addresses of the complete word, measured in the given context. -/
noncomputable abbrev ledger98 {g h : Ctx} (account : Ctx) (w : Word Fr g h) :=
  keptByFragments (Rec := Rec) keptFrag account w

end Seeker.Descent098
