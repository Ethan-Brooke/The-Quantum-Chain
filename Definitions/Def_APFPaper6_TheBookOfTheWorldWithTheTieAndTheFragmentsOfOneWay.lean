/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-26; not gated, not reviewed)
name: APFPaper6_TheBookOfTheWorldWithTheTieAndTheFragmentsOfOneWay
title: The book of the world with the tie: each way is party to the records of its own marks and both ways are party to every record of the mark of the pair; and which fragments are one way's own
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word of 2026-11-26, 15:43 Pacific time: "lets cnsult gauage and quantum form to fix what is
 broken before we move on". A direction. No ruling.
 The world with the tie is this seat's, of 2026-11-20 (Def_APFPaper6_TheTieAsAWord). Its records, its
 fragments and what each fragment does are used as they stand. The book of records is pass 213's.
status: SUPPLIED definitions. That both ways are party to a record of the mark of the pair is THIS SEAT'S
 READING of that world: a making of the mark of the pair acts where both ways are at one place. In that
 world's own data the record of the mark of the pair is the record of one distinction, the mark of the pair.
 No declared input is consumed.
statement: tiedParty; ofWay.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Definitions.Def_APFPaper6_TheTieAsAWord

set_option autoImplicit false

namespace APFPaper6.TiedGrid

/-- The book of the world with the tie. `true` is the first way and `false` the second. A way is party
to the records of its own marks. Both ways are party to every record of the mark of the pair. -/
def tiedParty : Bool → Rc → Prop
  | w, Sum.inl r => r.1 = w
  | _, Sum.inr _ => True

/-- The fragments that are one way's own: a reading or a making by that way, and the record of the
rule for that way. A reading or a making of the mark of the pair is neither way's own. -/
def ofWay (w : Bool) : {g h : Ctx} → Fr g h → Prop
  | _, _, .rd _ w' _ _ => w' = w
  | _, _, .rdPair _ _ _ => False
  | _, _, .mk _ w' _ _ => w' = w
  | _, _, .mkPair _ _ _ => False
  | _, _, .tick1 _ => w = true
  | _, _, .tick2 _ => w = false

end APFPaper6.TiedGrid
