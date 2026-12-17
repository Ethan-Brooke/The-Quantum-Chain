/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_different_words_do_not_help_even_if_only_the_full_continuation_classes_are_required
title: A common physical starting class cannot supply even the two demanded continuation classes
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: A common physical starting class cannot supply even the two demanded continuation classes. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_an_equivalent_blank_product_at_full_focus_has_the_same_two_starting_edges
import Theorems.Thm_APFSeeker_the_one_tick_offers_distinguish_the_actual_before_and_shifted_number_pairs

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

open Seeker.Knock132 (afterMem)

theorem freeTransfer (C : NNReal) {x y s t : Room} (eq : Return.cls C x = Return.cls C y)
    (w : Word Fr gTwo gTwo) (free : charge w = ∅)
    (a : Executes step w x s) (b : Executes step w y t) : Return.cls C s = Return.cls C t := by
  have e : InClass C gTwo s = InClass C gTwo t := by
    funext v
    have h := sameAt C eq (w.append v.2)
    rw [Close124.fitsAfter C w a,Close124.fitsAfter C w b,free,Finset.empty_union] at h
    exact propext h
  exact Quot.sound e

theorem toFocus (C : NNReal) {s : Room} (p : Joint2)
    (e : Return.cls C s = Return.cls C (prior (initial p))) :
    Return.cls C (FieldLap130.afterLap false s) = Return.cls C (initial p) := by
  obtain ⟨c,a,b⟩ := focus C (initial p)
  exact (freeTransfer C e _ c (FieldLap130.run false s) a).trans b

theorem preserved (C : NNReal) (hc : 1 ≤ C)
    {x y s t : Room} (eq : Return.cls C x = Return.cls C y)
    (u v : Word Fr gTwo gTwo) (a : Executes step u x s) (b : Executes step v y t)
    (p q : Joint2) (lp : light p) (lq : light q)
    (es : Return.cls C s = Return.cls C (initial p))
    (et : Return.cls C t = Return.cls C (initial q)) :
    splitLight (onlyAtJ site site p) ↔ splitLight (onlyAtJ site site q) := by
  obtain ⟨empty,left,right⟩ := needEdges C hc p lp es
  obtain ⟨n,m,lx,rx,phase,probe,free,go⟩ := recover u a empty left right
  obtain ⟨empty',left',right'⟩ := needEdges C hc q lq et
  obtain ⟨r,d,l',r',phase',_⟩ := recover v b empty' left' right'
  obtain ⟨ly,ry⟩ := sameEdges C hc eq lx rx
  obtain ⟨z,ex,hz⟩ := go x
  obtain ⟨w,ey,hw⟩ := go y
  have compare := splitAt C hc (freeTransfer C eq probe free ex ey)
  rw [hz,hw] at compare
  rw [← uniqueEdge ly l',← uniqueEdge ry r'] at phase'
  exact (splitAt C hc es).symm.trans ((invariantSplit phase).trans
    (compare.trans ((invariantSplit phase').symm.trans (splitAt C hc et))))

theorem noProfiles (C : NNReal) (hc : 1 ≤ C) (m : Memory) (h : ∀ j, held (context89 m j))
    {x y s t : Room} (eq : Return.cls C x = Return.cls C y)
    (u v : Word Fr gTwo gTwo) (a : Executes step u x s) (b : Executes step v y t)
    (es : Return.cls C s = Return.cls C (prior (initial (demand m)))) :
    Return.cls C t ≠ Return.cls C (prior (initial (demand (afterMem 0 m)))) := by
  intro et
  have ex := (executes_append step u (FieldLap130.lap false) x _).mpr
    ⟨s,a,FieldLap130.run false s⟩
  have ey := (executes_append step v (FieldLap130.lap false) y _).mpr
    ⟨t,b,FieldLap130.run false t⟩
  exact distinct m h (preserved C hc eq _ _ ex ey _ _ (allLive m h)
    (allLive _ (Knock132.heldAfter 0 m h)) (toFocus C _ es) (toFocus C _ et))

end Seeker.Loader244
