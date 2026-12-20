/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_the_one_tick_offers_test_the_relative_number_with_a_single_address
title: Two separate one-address offers after the focus test the relative number without needing an amplitude meter
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: Two separate one-address offers after the focus test the relative number without needing an amplitude meter. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoWindowsAndTheSingleWayProbes

set_option autoImplicit false

namespace Seeker.Loader244

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ gainPair tickFirst tickSecond)
open APFPaper6.TwoWays (Joint2 pairOf)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Pair083 (named83)
open Seeker.Derivation (sameWord flatFinish flatWrite flatCut zeroGain)
open Seeker.RingTest (D J rev readD)
open Seeker.Contact (Memory)
open Seeker.Domain089 (context89)
open APFPaper5.K1.SideAndRing (held)
open APFMark.Inside (signZ twoModulators)
open Seeker.Fork240 Seeker.Source241 Seeker.Source242 Seeker.Raw243
open APFPaper6.MarkWorld (SideOpen relay)
open APFPaper6.MarkGrid (ahead behind tickField)
open APFPaper6.TwoWaysGrid (swapJ openSecondAt madeF madePairF)
open APFOne.CornerScalar (field joint num)
open Seeker.Coupling (height)

open APFPaper6.TwoWaysGrid (openAt openFirstAt)

theorem fee (b : Bool) :
    charge (test b) = {Sum.inl (TiedGrid.wayRec true (1,0) (point b) b)} := by
  simp [test,Word.single,charge,keptByFragments,keptFrag,TiedGrid.kf,inlE]

theorem ask (C : NNReal) (hc : 1 ≤ C) (s : Room) (b : Bool) :
    InClass C gTwo s ⟨nextCtx,test b⟩ ↔ branch b s.1.2 := by
  have fit : calibration gTwo (charge (test b)) ≤ cap C gTwo := by
    rw [fee]
    exact le_trans (by simp [calibration]) (capacity C hc)
  constructor
  · rintro ⟨⟨_,_,⟨_,rfl⟩,_,⟨h,_⟩,_⟩,_⟩
    exact h
  · intro go
    exact ⟨⟨_,_,⟨trivial,rfl⟩,_,⟨go,rfl⟩,rfl⟩,fit⟩

theorem atColumn (u : Joint2) (b : Bool) :
    branch b (onlyAtJ site site u) ↔
      TwoWays.firstOpen b (tickFirst 1 (onlyAtJ site site u) (point b) site) := by
  constructor
  · rintro ⟨q,h⟩
    by_cases e : q = site
    · exact e ▸ h
    · cases b <;> simp [tickFirst,tickField,onlyAtJ,e,swapJ,relay,zeroJ,TwoWays.firstOpen] at h
  · intro h
    exact ⟨site,h⟩

theorem invariantBranch (b : Bool) {F G : JField} (h : phaseOf G F) :
    branch b G ↔ branch b F := by
  obtain ⟨x,y,v,rfl⟩ := h
  unfold branch
  rw [(CornerScalar.tick _ _ _).1]
  apply exists_congr
  intro q
  rcases v with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    cases b <;> simp [TwoWays.firstOpen,field,joint,num,TwoWays.cmul,Num4.ext_iff] <;> tauto

theorem invariantSplit {F G : JField} (h : phaseOf G F) : splitLight G ↔ splitLight F :=
  and_congr (invariantBranch true h) (invariantBranch false h)

end Seeker.Loader244
