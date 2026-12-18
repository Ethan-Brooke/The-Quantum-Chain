/-
APF Foundation Ledger — private research, Seeker 273
name: APFSeeker_the_diagonal_relation_transports_every_successful_fragment
title: Every successful native fragment on the selected component also runs on the full field
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, FieldContinuation, Source241, Witness271 and Contact272.
statement: Every successful native fragment on the selected component also runs on the full field. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_diagonal_reading_follows_either_traveling_clock_and_the_coupled_knock
import Theorems.Thm_APFSeeker_single_and_joint_makes_preserve_the_diagonal_reading
import Theorems.Thm_APFSeeker_a_nonzero_component_of_a_diagonal_reading_requires_a_nonzero_input

set_option autoImplicit false

namespace Seeker.Choice273

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open APFOne.FieldContinuation (Tree answer terminal)
open Seeker.Source241 (written)
open Seeker.Fork240 (ready history)
open Seeker.Arrival255 (src)
open Seeker.Past245 (W)
open Seeker.Witness271 (four five slot atGate matched)
open Seeker.Fork240 (hops joined both endRoom finish close takeSide after first singleTest
  test readBoth entry check pos keeps readIff firstRun keptTask notPair freeHops)
open Seeker.Witness271 (back inlet serves bothOrders)
open Seeker.Home263 (outputField)
open Seeker.Raw267 (reference)
open Seeker.Contact272 (completed reached front atFirst atSecond checkTwo contacts firstDone)

theorem one {g h : Ctx} (f : Fr g h) (x y : St g)
    (r : shadow x y) (run : runs f y) :
    runs f x ∧ shadow (act f x) (act f y) := by
  obtain ⟨⟨book,marks⟩,b,n,eq⟩ := r
  cases f with
  | marks a f =>
    refine ⟨?_,⟨book,congrArg (APFMark.Words.act f) marks⟩,b,n,eq⟩
    change APFMark.Words.runs f x.2
    rw [marks]
    exact run
  | knockBoth a =>
    refine ⟨trivial,⟨book,congrArg
      (fun z => APFMark.Inside.knockFirst (APFMark.Inside.knockSecond z)) marks⟩,b,n+2,?_⟩
    exact (scanTurn 1 b n x.1.2).trans ((congrArg turnField eq).trans
      (scanTurn 2 0 n y.1.2).symm)
  | @grid c c' m u =>
    cases u with
    | rd | rdPair =>
      refine ⟨?_,⟨book,marks⟩,b,n,eq⟩
      change x.1.1 _ = true
      rw [book]
      exact run
    | tick1 =>
      refine ⟨trivial,⟨book,marks⟩,b,n+1,?_⟩
      exact (scanFirst 1 b n _ x.1.2).trans ((congrArg (tickFirst _) eq).trans
        (scanFirst 2 0 n _ y.1.2).symm)
    | tick2 =>
      refine ⟨trivial,⟨book,marks⟩,b,n+1,?_⟩
      exact (scanSecond 1 b n _ x.1.2).trans ((congrArg (tickSecond _) eq).trans
        (scanSecond 2 0 n _ y.1.2).symm)
    | mk w p s =>
      refine ⟨?_,⟨congrArg (fun (u : TiedGrid.Rc → Bool) => Function.update u (TiedGrid.wayRec w c p s) true)
        book,marks⟩,b,n,(scanSingle 1 b n w p s x.1.2).trans
        ((congrArg (TwoWaysGrid.madeF w p s) eq).trans (scanSingle 2 0 n w p s y.1.2).symm)⟩
      cases w
      · obtain ⟨q,t⟩ := run
        have e := congrFun (congrFun eq q) p
        simp only [scan,zero_mul] at e
        exact ⟨q,openSecond s e t⟩
      · obtain ⟨q,t⟩ := run
        have e := congrFun (congrFun eq p) q
        simp only [scan,zero_mul] at e
        exact ⟨q,openFirst s e t⟩
    | mkPair p s =>
      refine ⟨?_,⟨congrArg (fun (u : TiedGrid.Rc → Bool) => Function.update u (TiedGrid.pairRec c p s) true)
        book,marks⟩,b,n,(scanPair 1 b n p s x.1.2).trans
        ((congrArg (TwoWaysGrid.madePairF p s) eq).trans (scanPair 2 0 n p s y.1.2).symm)⟩
      have e := congrFun (congrFun eq p) p
      simp only [scan,zero_mul] at e
      exact openPair s e run

end Seeker.Choice273
