/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_the_exposed_corner_gives_a_fourth_key_test_at_each_positive_depth
title: One more charged address tests the lower component at the actual leading corner at every positive depth
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: One more charged address tests the lower component at the actual leading corner at every positive depth. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_signed_site_turn_is_hidden_from_every_paid_three_address_word_at_every_depth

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

theorem extraPrice (q : V3) (s : Bool) : extent q s := by
  have a : charge (request q s) = {newKey q s} := by
    simp [request,newKey,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE]
  have b : newKey q s ∉ keys := by
    change newKey q s ∉ resource gTwo (pKeepTwo site).val
    rw [ServingMotion.original_records]
    simp [newKey,TiedGrid.wayRec,TiedGrid.pairRec,inlE,inrE]
  refine ⟨a,b,?_⟩
  intro l h
  have p : charge (l.append (request q s)) = insert (newKey q s) keys := by
    rw [charge_append,h,a,Finset.union_comm,Finset.singleton_union]
  have size : keys.card = 3 := by
    have t := ServingMotion.exact_bill site
    change (keys.card : NNReal) = 3 at t
    exact_mod_cast t
  have price : calibration gTwo (charge (l.append (request q s))) = 4 := by
    change ((charge (l.append (request q s))).card : NNReal) = 4
    rw [p,Finset.card_insert_of_notMem b,size]
    norm_num
  exact ⟨p,price,fun ε => by unfold Price086.bill86; rw [price,mul_comm]⟩

theorem lowerGate (x : Room) (q : V3) :
    (∃ z, Executes step (request q false) x z) ↔
    ∃ p, (see x.1.2 p q).1.2 ≠ 0 ∨ (see x.1.2 p q).2.2 ≠ 0 := by
  rw [request,runOne]
  change (∃ p, TwoWays.secondOpen false (x.1.2 p q)) ↔ _
  apply exists_congr
  intro p
  simp [see,toC,TwoWays.secondOpen,MarkWorld.SideOpen,Complex.ext_iff]
  tauto

theorem corner (n : ℕ) (c d : ℤ) (hd : d ≠ 0) :
    ∃ q, height q = 3*((n:ℤ)+1) ∧ extent q false ∧
    separates (signed c d (endpoint (n+1))) (endpoint (n+1)) (request q false) := by
  obtain ⟨q,_,_,_,hq,_,_,_,x,_,_⟩ := tips n
  refine ⟨q,hq,extraPrice _ _,?_⟩
  unfold separates
  rw [lowerGate,lowerGate,seesSigned]
  change (∃ p, (mix c d (flight (n+1)) p q).1.2 ≠ 0 ∨
    (mix c d (flight (n+1)) p q).2.2 ≠ 0) ∧ ¬ ∃ p, (flight (n+1) p q).1.2 ≠ 0 ∨
      (flight (n+1) p q).2.2 ≠ 0
  constructor
  · refine ⟨site,Or.inr ?_⟩
    simp [mix,x,spin,signLive,hd]
  · rintro ⟨p,h⟩
    by_cases e : p = site
    · subst p; simp [x] at h
    simp [heldHere _ p q e] at h
end

end Seeker.Scope214
