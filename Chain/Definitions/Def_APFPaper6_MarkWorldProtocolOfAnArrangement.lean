/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper6_MarkWorldProtocolOfAnArrangement
title: In the mark world of 2026-11-20, the protocol at a context for an arrangement of Spencer-Brown's marks
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 19:54 Pacific time ("Yes, let’s take that up and then plan
 to return to this with its lessons in hand"), given on the page that session EthanBrooke-01WrrBvt filed
 for this seat, whose item 4 asks whether the mark world of 2026-11-20 already does what is asked.
 Def_APFPaper6_MarkWorldSourceData (this seat's, 2026-11-20). Def_LawsOfForm_Arithmetic, the archive's
 file. FOUNDATION_INPUTS is not consumed.
standing: one definition. IT IS A TYPING CHOICE AND IS NOT RULED. It sends an arrangement to the protocol
 of what the arrangement comes to when it is simplified: the mark, or blank.
statement: one definition, and no claim.
contents: protocolOfArrangement: at a context, the reading protocol that keeps the record of the marked
 side when the arrangement's value is marked, and the protocol that keeps nothing when it is not.
choice_made: the mark world of 2026-11-20 has a record for each side of a mark. An arrangement is sent to
 the record of the marked side only. Whether a mark has one record or one for each side is not ruled.
-/
import Definitions.Def_APFPaper6_MarkWorldSourceData
import Definitions.Def_LawsOfForm_Arithmetic

set_option autoImplicit false
namespace APFPaper6.MarkWorld

/-- The protocol at a context for an arrangement of marks: it keeps the record of the marked side when
the arrangement's value is marked, and keeps nothing when it is not. A typing choice. -/
def protocolOfArrangement (g : Fin 3) (a : LawsOfForm.Form) : Pr g :=
  pOf g (if LawsOfForm.value a then [true] else [])

end APFPaper6.MarkWorld
