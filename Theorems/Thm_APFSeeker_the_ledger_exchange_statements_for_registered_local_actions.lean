/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 146
name: APFSeeker_the_ledger_exchange_statements_for_registered_local_actions
title: Ledger exchange in the registered local actions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 146, LedgerExchange146.lean and its original source and build records.
statement: Establishes ledger exchange results for registered local actions, in the original packet's stated domain.
-/
import Definitions.Def_APFSeeker_TheLedgerExchangeForRegisteredLocalActions

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open APFOne.OccupiedFlight (charge)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (keys)

open Seeker.TwoHomes145 (remote extra)

namespace Seeker.Exchange146

private theorem marksFixed (s : Finset (Fin (gTwo.2.dims.1 + 1))) :
    (s.map (inrE gTwo)).map embed = s.map (inrE gTwo) := by
  rw [Finset.map_map]
  rfl

theorem kept {g h : Ctx} (f : Fr g h) :
    keptFrag gTwo _ _ (frag f) = (keptFrag gTwo _ _ f).map embed := by
  cases f with
  | marks _ _ => exact (marksFixed _).symm
  | knockBoth _ => exact (marksFixed _).symm
  | grid _ k =>
    cases k <;> simp only [frag,gridStep,keptFrag,TiedGrid.kf,Finset.map_singleton,Finset.map_empty]
    all_goals first
      | rfl
      | exact congrArg (fun k : TiedGrid.Rc => ({Sum.inl k} : Finset (Rec gTwo))) (wayKey _ _ _ _).symm

theorem whole {g h : Ctx} (u : Word Fr g h) : charge (word u) = (charge u).map embed := by
  induction u with
  | nil => rfl
  | cons f u ih =>
    change keptFrag gTwo _ _ (frag f) ∪ charge (word u) = (keptFrag gTwo _ _ f ∪ charge u).map embed
    rw [kept,ih,Finset.map_union]

theorem oldFixed : (insert extra keys).map embed = insert extra keys := by
  rw [Finset.map_insert,show embed extra = extra from rfl]
  congr 1
  change (resource gTwo (pKeepTwo site).val).map embed = resource gTwo (pKeepTwo site).val
  rw [ServingMotion.original_records,Finset.map_union,marksFixed]
  simp only [Finset.map_singleton]
  rfl

theorem fullBill {j : Ctx} (u : Word Fr gTwo j) :
    calibration gTwo (insert extra keys ∪ charge (word u)) =
      calibration gTwo (insert extra keys ∪ charge u) := by
  rw [whole, ← oldFixed, ← Finset.map_union]
  change (((_ : Finset (Rec gTwo)).map embed).card : NNReal) = _
  rw [Finset.card_map, oldFixed]
  rfl

end Seeker.Exchange146
