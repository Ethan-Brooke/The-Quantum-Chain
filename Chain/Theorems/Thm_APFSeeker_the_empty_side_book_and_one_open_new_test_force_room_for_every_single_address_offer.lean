/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_the_empty_side_book_and_one_open_new_test_force_room_for_every_single_address_offer
title: A matching executed prefix must have room for one more key because a spent side would already permit its read
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: A matching executed prefix must have room for one more key because a spent side would already permit its read. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_an_address_kept_by_a_native_grid_fragment_is_on_in_the_reached_book
import Theorems.Thm_APFSeeker_the_exposed_corner_gives_a_fourth_key_test_at_each_positive_depth

set_option autoImplicit false
namespace Seeker.Scope214
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

open APFOne.OccupiedFlight APFOne.TurnWriter

theorem blank (n : ℕ) (c d : ℤ) (q : V3) :
    (signed c d (endpoint n)).1.1 (TiedGrid.wayRec false (0,0) q false) = false := by
  change decide (TiedGrid.wayRec false (0,0) q false = pairKey site) = false
  simp [TiedGrid.wayRec,pairKey,TiedGrid.pairRec]

theorem headroom (C : NNReal) (large : 4 ≤ cap C gTwo) (x z : Room)
    (p : Word Fr gTwo gTwo) (run : Executes step p x z)
    (n : ℕ) (c d : ℤ) (nd : d ≠ 0)
    (same : ∀ w : Word Fr gTwo gTwo,
      paid C (signed c d (endpoint (n+1))) ⟨gTwo,w⟩ ↔
        InClass C gTwo x ⟨gTwo,p.append w⟩) :
    ((charge p).card : NNReal) + 1 ≤ cap C gTwo := by
  obtain ⟨q,_,cost,yes,_⟩ := corner n c d nd
  have target := (cost.2.2 Coupling.trial Coupling.cost.2.1).2.1
  rw [charge_append,Coupling.cost.2.1] at target
  have permitted := (same (request q false)).mp ⟨yes,by
    change calibration gTwo (keys ∪ charge (request q false)) ≤ _
    rw [target]; exact large⟩
  have bound := ((Close124.fitsAfter C _ run _).mp permitted).2
  have fresh : newKey q false ∉ charge p := by
    intro spent
    let read : Word Fr gTwo gTwo := Word.single (.grid gTwo.2 (.rd (0,0) false q false))
    have price : charge read = charge (request q false) := by
      rw [cost.1]
      simp [read,newKey,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE]
    have a : InClass C gTwo x ⟨gTwo,p.append read⟩ := by
      rw [Close124.fitsAfter C _ run read]
      refine ⟨?_,by rw [price]; exact bound⟩
      rw [show read = Word.single (.grid gTwo.2 (.rd (0,0) false q false)) from rfl,runOne]
      exact keptOn p _ _ run (TiedGrid.wayRec false (0,0) q false) spent
    have bad := ((same read).mpr a).1
    change ∃ t, Executes step (Word.single (.grid gTwo.2 (.rd (0,0) false q false)))
      (signed c d (endpoint (n+1))) t at bad
    rw [runOne] at bad
    change (signed c d (endpoint (n+1))).1.1 (TiedGrid.wayRec false (0,0) q false) = true at bad
    rw [blank] at bad
    contradiction
  change ((charge p ∪ charge (request q false)).card : NNReal) ≤ _ at bound
  rw [cost.1,Finset.union_comm,Finset.singleton_union,Finset.card_insert_of_notMem fresh,
    Nat.cast_add,Nat.cast_one] at bound
  exact bound
end

end Seeker.Scope214
