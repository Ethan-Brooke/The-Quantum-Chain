/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheVariantTurnedAtAPlaceForEitherWayWithThatWaysRecordsExchanged
title: Step 2 for either way: the variant turned at a place for a given way, with the links there flipped and that way's records there exchanged; the exchange of a fragment and of a word for that way; and the words with no tick of that way
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 06:38 Pacific: "Proceed", to the rest of step 2 (note of pass 233: the second
 way, and the tick or the hop). A direction. No ruling. Def_APFOne_TheVariantTurnedWithItsWaysRecordsExchanged
 (the first way's map of pass 233, which is the case of the first way here).
status: SUPPLIED definitions. One map for either way; pass 233's map is its case for the first way, shown by
 theorem in the theorem file of this pass. Later passes use this one.
statement: in words.
 1. recSwapW w p: a record of way w at place p exchanged for the record of its other side; every other
    record left.
 2. gaugeW w p: way w turned at p, its records there exchanged, and the links at p flipped.
 3. exchW w p: a fragment with the side of a reading or a making by way w at p exchanged.
 4. exchWordW w p: a word with every fragment so exchanged.
 5. isTickOf w: whether a fragment is a tick of way w.
 6. NoTickOf w: a word with no tick of way w in it.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheVariantTurnedWithItsWaysRecordsExchanged

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.Linked

open APFPaper6.TiedGrid

/-- 1. A record of way `w` at `p` exchanged for the record of its other side. -/
def recSwapW (w : Bool) (p : V3) : Rc → Rc
  | Sum.inl r => if r.1 = w ∧ r.2.1 = p then Sum.inl (r.1, r.2.1, r.2.2.1, !r.2.2.2) else Sum.inl r
  | Sum.inr r => Sum.inr r

/-- 2. Way `w` turned at `p`, its records there exchanged, and the links at `p` flipped. -/
def gaugeW (w : Bool) (p : V3) (x : SL) : SL :=
  ((x.1.1 ∘ recSwapW w p, turnField w p x.1.2), fun c q => if q = p then !x.2 c q else x.2 c q)

/-- 3. A fragment with the side of a reading or a making by way `w` at `p` exchanged. -/
def exchW (w : Bool) (p : V3) : {g h : Ctx} → Fr g h → Fr g h
  | _, _, .rd c w' p' s => .rd c w' p' (if w' = w ∧ p' = p then !s else s)
  | _, _, .rdPair c p' u => .rdPair c p' u
  | _, _, .mk c w' p' s => .mk c w' p' (if w' = w ∧ p' = p then !s else s)
  | _, _, .mkPair c p' u => .mkPair c p' u
  | _, _, .tick1 c => .tick1 c
  | _, _, .tick2 c => .tick2 c

/-- 4. A word with every fragment so exchanged. -/
def exchWordW (w : Bool) (p : V3) : {g h : Ctx} → APFPaper1.Continuation.Word Fr g h →
    APFPaper1.Continuation.Word Fr g h
  | _, _, .nil g => .nil g
  | _, _, .cons f ws => .cons (exchW w p f) (exchWordW w p ws)

/-- 5. Whether a fragment is a tick of way `w`: `tick1` is the first way's, `tick2` the second's. -/
def isTickOf (w : Bool) : {g h : Ctx} → Fr g h → Bool
  | _, _, .tick1 _ => w
  | _, _, .tick2 _ => !w
  | _, _, _ => false

/-- 6. A word with no tick of way `w` in it. -/
def NoTickOf (w : Bool) : {g h : Ctx} → APFPaper1.Continuation.Word Fr g h → Prop
  | _, _, .nil _ => True
  | _, _, .cons f ws => isTickOf w f = false ∧ NoTickOf w ws

end APFOne.Linked
