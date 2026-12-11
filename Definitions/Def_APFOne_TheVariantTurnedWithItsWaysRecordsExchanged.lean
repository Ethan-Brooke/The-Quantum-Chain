/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-27; not gated, not reviewed)
name: APFOne_TheVariantTurnedWithItsWaysRecordsExchanged
title: Step 2 of building the variant as a world: the first way turned at a place with its own records there exchanged, the fragments and words with that way's readings and makings there exchanged, and the words with no tick
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-27 06:27 Pacific: "Proceed", to step 2 of the plan (pass 232: the variant at
 turned links, where the turned way's own makings and records are exchanged). A direction. No ruling.
 Def_APFOne_TheVariantsStepAndWhatCanFollowInIt. Def_APFOne_TheVariantWithLinksWhoseMakingOfTheTieReadsThePairThroughTheLink
 (turnField). Def_APFPaper1_ContinuationWords (Word).
status: SUPPLIED definitions. The map here is a turn of the first way at one place, made into a map that
 also exchanges that way's own records at that place; it is not a word of the variant. The second way's is
 the same with the roles exchanged and is not typed here.
statement: in words.
 1. recSwap p: a record of the first way at place p exchanged for the record of its other side; every other
    record left.
 2. gauge1 p: the first way turned at p, its records there exchanged, and the links at p turned.
 3. exch1 p: a fragment with the side of a reading or a making by the first way at p exchanged.
 4. exchWord1 p: a word with every fragment so exchanged.
 5. NoTick: a word with no tick in it.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. Nothing here is a gauge group or a field.
-/
import Definitions.Def_APFOne_TheVariantsStepAndWhatCanFollowInIt

set_option autoImplicit false
open APFPaper6.TurnRule3

namespace APFOne.Linked

open APFPaper6.TiedGrid

/-- 1. A record of the first way at `p` exchanged for the record of its other side. -/
def recSwap (p : V3) : Rc → Rc
  | Sum.inl r => if r.1 = true ∧ r.2.1 = p then Sum.inl (r.1, r.2.1, r.2.2.1, !r.2.2.2) else Sum.inl r
  | Sum.inr r => Sum.inr r

/-- 2. The first way turned at `p`, its records there exchanged, and the links at `p` turned. -/
def gauge1 (p : V3) (x : SL) : SL :=
  ((x.1.1 ∘ recSwap p, turnField true p x.1.2), fun c q => if q = p then !x.2 c q else x.2 c q)

/-- 3. A fragment with the side of a reading or a making by the first way at `p` exchanged. -/
def exch1 (p : V3) : {g h : Ctx} → Fr g h → Fr g h
  | _, _, .rd c w' p' s => .rd c w' p' (if w' = true ∧ p' = p then !s else s)
  | _, _, .rdPair c p' u => .rdPair c p' u
  | _, _, .mk c w' p' s => .mk c w' p' (if w' = true ∧ p' = p then !s else s)
  | _, _, .mkPair c p' u => .mkPair c p' u
  | _, _, .tick1 c => .tick1 c
  | _, _, .tick2 c => .tick2 c

/-- 4. A word with every fragment so exchanged. -/
def exchWord1 (p : V3) : {g h : Ctx} → APFPaper1.Continuation.Word Fr g h →
    APFPaper1.Continuation.Word Fr g h
  | _, _, .nil g => .nil g
  | _, _, .cons f w => .cons (exch1 p f) (exchWord1 p w)

/-- Whether a fragment is a tick. -/
def isTick : {g h : Ctx} → Fr g h → Bool
  | _, _, .tick1 _ => true
  | _, _, .tick2 _ => true
  | _, _, _ => false

/-- 5. A word with no tick in it. -/
def NoTick : {g h : Ctx} → APFPaper1.Continuation.Word Fr g h → Prop
  | _, _, .nil _ => True
  | _, _, .cons f w => isTick f = false ∧ NoTick w

end APFOne.Linked
