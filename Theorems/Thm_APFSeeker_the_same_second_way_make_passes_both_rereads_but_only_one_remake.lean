/-
APF Foundation Ledger — private research, Seeker 272
name: APFSeeker_the_same_second_way_make_passes_both_rereads_but_only_one_remake
title: Rereading and remaking have different effects on the same next native make
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuations, Paper 5 Supplement v7.33 on instrument accounting, APFOne, Fork240, Before117, Source241, Remainder269 and Witness271.
statement: Rereading and remaking have different effects on the same next native make. Supplied world and the original typed continuation domain.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_both_single_way_makes_are_open_before_the_first_one_filters_the_field

set_option autoImplicit false

namespace Seeker.Contact272

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond swapJ gainPair)
open APFPaper6.MarkGrid (tickField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Return (satisfies cls)
open Seeker.Before117 (mirror spin reflectAt reflectTick)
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

theorem firstDone (s : St both) (again : Bool)
    (book : s.1.1 (entry true false) = true) (go : runs (takeSide true false) s) :
    Executes step (front again) s (atFirst s again) ∧
    (atFirst s again).1.1 (entry true false) = true ∧
    (atFirst s again).1.1 = s.1.1 ∧ (atFirst s again).2 = s.2 := by
  cases again
  · exact ⟨⟨_,⟨book,rfl⟩,rfl⟩,book,rfl,rfl⟩
  · refine ⟨firstRun s false go,keeps s true false,?_,rfl⟩
    change Function.update s.1.1 (entry true false) true = _
    funext r
    by_cases t : r = entry true false
    · rw [t,Function.update_self,book]
    · rw [Function.update_of_ne t]

theorem lastDone (s : St both) (h : s.1.1 (entry true false) = true) (z : St both) :
    Executes step (readBoth false false) s z ↔
    runs (takeSide false false) s ∧ z = after s false false := by
  constructor
  · rintro ⟨_,⟨ok,rfl⟩,_,⟨_,rfl⟩,_,⟨_,rfl⟩,e⟩
    cases e
    exact ⟨ok,rfl⟩
  · rintro ⟨ok,rfl⟩
    have saved : (after s false false).1.1 (entry true false) = true := by
      change Function.update s.1.1 (entry false false) true (entry true false) = true
      rw [Function.update_of_ne (by intro e; cases e),h]
    exact ⟨_,⟨ok,rfl⟩,_,⟨keeps ..,rfl⟩,_,⟨saved,rfl⟩,rfl⟩

theorem compare (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (m : Memory) (e again : Bool) (z : St both) :
    let s := joined (ready (atGate m e))
    Executes step (checkTwo again) s z ↔
      (again = false ∨ e = false) ∧ z = atSecond s again := by
  intro s
  obtain ⟨lit,_,can,a,b⟩ := contacts C hc hr m e
  obtain ⟨run,k,_⟩ := firstDone s again lit can
  have testAt : runs (takeSide false false) (atFirst s again) ↔
      again = false ∨ e = false := by
    cases again
    · exact iff_of_true a (Or.inl rfl)
    · exact b.trans (or_iff_right (by decide : ¬ true = false)).symm
  rw [checkTwo,executes_append]
  constructor
  · rintro ⟨v,p,q⟩
    have eq : v = atFirst s again := (Pair083.reached83 _ p).symm.trans
      (Pair083.reached83 _ run)
    subst v
    exact (and_congr_left (fun _ => testAt)).mp ((lastDone _ k z).mp q)
  · rintro ⟨p,q⟩
    exact ⟨_,run,(lastDone _ k z).mpr ⟨testAt.mpr p,q⟩⟩

end Seeker.Contact272
