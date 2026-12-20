/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_no_last_acquisition_leaves_both_required_edges_and_the_two_live_columns
title: Neither a one-way make nor a pair make can be the last acquisition before the required focus
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: Neither a one-way make nor a pair make can be the last acquisition before the required focus. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheTwoLiveEdgesOfAFullIncomingPair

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

theorem neither (p : V3) (b s : Bool) (F : JField) (n m : ℕ) :
    ¬ shape n m (madeF b p s F) := by
  rintro ⟨⟨_,q,_,r,h⟩,⟨_,q',_,r',h'⟩,⟨_,a,_,c,t⟩,⟨_,a',_,c',t'⟩,_⟩
  cases b
  · cases s
    · simp [madeF,TwoWaysGrid.madeSecondF] at t
      split at t <;> simp [zeroJ,TwoWays.secondOpen,TwoWays.gainSecond,MarkWorld.partOn,SideOpen] at t
    · simp [madeF,TwoWaysGrid.madeSecondF] at t'
      split at t' <;> simp [zeroJ,TwoWays.secondOpen,TwoWays.gainSecond,MarkWorld.partOn,SideOpen] at t'
  · cases s
    · simp [transpose,madeF,TwoWaysGrid.madeFirstF] at h
      split at h <;> simp [zeroJ,swapJ,TwoWays.secondOpen,TwoWays.gainFirst,SideOpen] at h
    · simp [transpose,madeF,TwoWaysGrid.madeFirstF] at h'
      split at h' <;> simp [zeroJ,swapJ,TwoWays.secondOpen,TwoWays.gainFirst,SideOpen] at h'

theorem onlyHeight (p : V3) (j : Joint2) (n : ℕ)
    (l : edge n (onlyAtJ p p j)) (h : upper n (onlyAtJ p p j)) : n = 0 := by
  obtain ⟨_,a,r,b,v⟩ := l
  obtain ⟨_,c,s,d,w⟩ := h
  have x : a = p := by
    by_contra ne
    simp [onlyAtJ,ne,zeroJ,TwoWays.secondOpen,SideOpen] at v
  have y : c = p := by
    by_contra ne
    simp [onlyAtJ,ne,zeroJ,TwoWays.secondOpen,SideOpen] at w
  rw [x] at r
  rw [y] at s
  omega

theorem noPair (p : V3) (b : Bool) (F : JField) (n m : ℕ) :
    ¬ shape n m (madePairF p b F) := by
  have a : transpose (madePairF p b F) = onlyAtJ p p (swapJ (gainPair b (F p p))) := by
    funext v w
    by_cases l : v = p <;> by_cases r : w = p <;>
      simp [transpose,madePairF,onlyAtJ,l,r,zeroJ,swapJ]
  rintro ⟨e,h,l,r,t⟩
  rw [a] at e h
  have hit := t (onlyHeight _ _ _ e h) (onlyHeight _ _ _ l r)
  by_cases hp : site = p <;> cases b <;>
    simp [bothColumns,madePairF,onlyAtJ,hp,gainPair,zeroJ,SideOpen] at hit

end Seeker.Loader244
