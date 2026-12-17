/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_even_an_expensive_candidate_cannot_match_the_paid_site_readings_when_a_fourth_address_fits
title: Every executed candidate from service fails the entire paid comparison at capacity four or above including its own spent union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: Every executed candidate from service fails the entire paid comparison at capacity four or above including its own spent union. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_no_word_from_service_can_reproduce_every_single_side_offer_of_the_site_target
import Theorems.Thm_APFSeeker_the_empty_side_book_and_one_open_new_test_force_room_for_every_single_address_offer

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
open APFPaper6.TwoWaysGrid (openAt)

theorem fitsOne (C : NNReal) {S : Finset (Rec gTwo)}
    (h : (S.card : NNReal) + 1 ≤ cap C gTwo) (r : Rec gTwo) :
    calibration gTwo (S ∪ {r}) ≤ cap C gTwo := by
  change ((S ∪ {r}).card : NNReal) ≤ _
  refine le_trans ?_ h
  rw [Finset.union_comm,Finset.singleton_union]
  exact_mod_cast Finset.card_insert_le r S

theorem noSubstitute (C : NNReal) (large : 4 ≤ cap C gTwo)
    (n : ℕ) (c d : ℤ) (nd : d ≠ 0) (x z : Room) (p : Word Fr gTwo gTwo)
    (run : Executes step p x z) (path : form 0 z.1.2) :
    ¬ ∀ w : Word Fr gTwo gTwo,
      paid C (signed c d (endpoint (n+1))) ⟨gTwo,w⟩ ↔
        InClass C gTwo x ⟨gTwo,p.append w⟩ := by
  intro same
  have room := headroom C large x z p run n c d nd same
  have init : (keys.card : NNReal) + 1 ≤ cap C gTwo := by
    have h := ServingMotion.exact_bill site
    change (keys.card : NNReal) = 3 at h
    rw [h]; norm_num; exact large
  apply noOffers path n c d nd
  intro way q s
  let f : Fr gTwo gTwo := .grid gTwo.2 (.mk (0,0) way q s)
  let r : Rec gTwo := .inl (TiedGrid.wayRec way (0,0) q s)
  have price : charge (Word.single f) = {r} := by
    simp [f,r,charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf,inlE]
  have e := same (Word.single f)
  rw [Close124.fitsAfter C _ run (Word.single f)] at e
  simp only [paid,price,fitsOne C room r,fitsOne C init r,and_true,runOne] at e
  exact e

theorem fromService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (large : 4 ≤ cap C gTwo) (n : ℕ) (c d : ℤ) (nd : d ≠ 0)
    (u : Word Fr gTwo gTwo) (z : Room)
    (run : Executes step (Coupling.trial.append u) (launch b) z) :
    ¬ ∀ w : Word Fr gTwo gTwo,
      paid C (signed c d (endpoint (n+1))) ⟨gTwo,w⟩ ↔
        InClass C gTwo (launch b) ⟨gTwo,(Coupling.trial.append u).append w⟩ := by
  obtain ⟨y,hit,tail⟩ := (executes_append step _ _ _ _).mp run
  have eq : y = served := (Pair083.reached83 _ hit).symm.trans
    (Pair083.reached83 _ (Mirror209.named C hc hr b).2.1.1)
  subst y
  exact noSubstitute C large n c d nd _ _ _ run (along u tail startForm)
end

end Seeker.Scope214
