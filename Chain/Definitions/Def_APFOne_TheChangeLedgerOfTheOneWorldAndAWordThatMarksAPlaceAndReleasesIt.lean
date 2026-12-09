/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFOne_TheChangeLedgerOfTheOneWorldAndAWordThatMarksAPlaceAndReleasesIt
title: The change ledger of the one world, where each fragment books each record it keeps each time it runs; the wire that clears every listed cell; and the word at the modulator that marks its place and then releases it
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 20:14 Pacific time: "Let’s get these all fixed then move on". A
 direction. No ruling. The author's ruling of 2026-11-26, 18:32 Pacific time: "A record can be released and
 taken again. The release is a change of what is recorded, so it pays its own cost. A record copied beyond
 reach is never released." The three ways of booking of 2026-11-26. The typing proposed to the second seat
 at 19:25 (MSG_033), not objected to: B06's bill is the records a word keeps, once each; releases are booked
 as changes on the change ledger.
status: SUPPLIED definitions. Choice: the change ledger counts, for each fragment of a word, the records it
 keeps, and adds them up; the one world's own bill, the records the word keeps once each, is left as it is.
 No declared input is consumed.
statement: changeCount; clearAll; markThenRelease.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFOne_TheSourceDataOfTheOneWorld

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3

namespace APFOne

/-- The change ledger of a word, read at `g0`: each fragment books each record it keeps, each time. -/
noncomputable def changeCount (g0 : Ctx) : {h k : Ctx} → Word Fr h k → ℕ
  | _, _, Word.nil _ => 0
  | _, _, Word.cons f w => (keptFrag g0 _ _ f).card + changeCount g0 w

/-- The wire that clears every listed cell and leaves every cell off the list as it is. -/
def clearAll (dims : Nat × Nat) : APFMark.Inside.Wire dims :=
  (fun _ => LawsOfForm.Expr.blank, fun j => LawsOfForm.Expr.var (dims.1 + 1 + j.val))

/-- At the modulator, beside a context of the grid: the wire that marks the place, then the wire that
clears it. -/
def markThenRelease (a : GCtx) :
    Word Fr (a, APFMark.Inside.modulator) (a, APFMark.Inside.modulator) :=
  Word.cons (Fr.marks a (APFMark.Words.Fr.wire APFMark.Inside.modulator
      (APFMark.Inside.prWire APFMark.Inside.modulator.dims
        (APFMark.Inside.marksAt APFMark.Inside.modulator Finset.univ))))
    (Word.cons (Fr.marks a (APFMark.Words.Fr.wire APFMark.Inside.modulator
        (clearAll APFMark.Inside.modulator.dims)))
      (Word.nil _))

end APFOne
