/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_TheTwoNativeResponsesSelectedByTheFourthAddress
title: The same listed book reading selects two executed response words on the original trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, the original listed grid and finite policy in the compact 097 certificate, and the fourth-address original trial.
status: On the named supplied original world and the specified two-branch policy.
statement: One policy inspects the listed fourth address and returns a native response word. The made entry gives one crossing, the blank entry two, on reached rooms with equal input memory. The prefix and exact bill are kept.
note: The supplied decision tree is not one primitive fragment or a required scheduler. Its look has no separate charging rule; the common reservation includes the looked-at address. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheSingleCellResponseToTheFourthAddress

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.FieldContinuation (Tree answer)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord flatFinish)
open Seeker.Price086 (bill86)
open Seeker.Return (satisfies)
open Seeker.Record119 (read bit)
open Seeker.Reuse116 (prefixWord finish)
open Seeker.Radius102 (test probeKey)
open Seeker.Action123 (move guarded)
open LawsOfForm (value)

namespace Seeker.Policy123

/-- This exact original listed coordinate reads the addressed book slot at the aligned clock. -/
def slot (q : V3) : Dist gTwo :=
  ⟨gridSide gTwo (.inl (false,q,true)), Or.inl ⟨_,rfl⟩⟩

/-- Two crossings are original operations; their Boolean output returns while each crossing runs. -/
def twice : Word Fr gTwo gTwo := move.append move

/-- A fixed policy on the listed book. Neither choice uses a failed-word oracle. -/
def offer (q : V3) : Tree (Word Fr gTwo gTwo) gTwo :=
  .look (fun listed => listed (slot q)) (.leaf (guarded q)) (.leaf twice)

end Seeker.Policy123
