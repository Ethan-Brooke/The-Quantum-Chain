/-
APF Foundation Ledger — private research, Seeker 244
name: APFSeeker_no_common_grid_can_load_the_two_actual_demands_even_with_different_routes
title: Changing the ring once prevents exact loading from a common grid even using different arbitrary successful words
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, the raw orientation clause, Source242 and Raw243.
statement: Changing the ring once prevents exact loading from a common grid even using different arbitrary successful words. The original world is supplied. Field assignments are distinguished from native steps.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_even_different_words_from_a_common_grid_can_only_supply_one_ratio_at_the_inlet
import Theorems.Thm_APFSeeker_changing_one_initial_ring_changes_the_required_ratio_even_when_both_products_are_live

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

theorem noDual (m : Memory) (heldBoth : ∀ j, held (context89 m j))
    {g h : Ctx} (u : Word Fr g gTwo) (v : Word Fr h gTwo)
    {x : St g} {y : St h} {a b : Room} (clocks : g.1 = h.1) (same : x.1.2 = y.1.2)
    (e : Executes step u x a) (d : Executes step v y b)
    (ea : a.1.2 = inlet (demand m)) : b.1.2 ≠ inlet (demand (afterMem 0 m)) :=
  fun eb => changed m heldBoth (oneInlet u v clocks same e d _ _
    (allLive m heldBoth) (allLive _ (Knock132.heldAfter 0 m heldBoth)) ea eb)

theorem alreadyEncoded (m : Memory) (h : ∀ j, held (context89 m j))
    {s t : Room} (grid : s.1.2 = inlet (demand m)) (w : Word Fr gTwo gTwo)
    (e : Executes step w s t) : t.1.2 ≠ inlet (demand (afterMem 0 m)) :=
  noDual m h (Word.nil gTwo) w (x := s) (y := s) (a := s) rfl rfl rfl e grid

theorem emptyStart (m : Memory) (h : ∀ j, held (context89 m j))
    {g : Ctx} (u : Word Fr g gTwo) {x : St g} {y : Room}
    (empty : x.1.2 = fun _ _ => zeroJ) (e : Executes step u x y) :
    y.1.2 ≠ inlet (demand m) := by
  intro hit
  have ex := (executes_append step u (FieldLap130.lap false) x _).mpr
    ⟨y,e,FieldLap130.run false y⟩
  have t : shape 0 0 (FieldLap130.afterLap false y).1.2 := by
    rw [lapHere _ y hit]
    exact atHome _ (eight _ (allLive m h))
  obtain ⟨_,_,⟨_,_,⟨_,_,_,_,live⟩,_,_⟩,_⟩ := rigidity _ ex t
  simp [empty,zeroJ,TwoWays.secondOpen,SideOpen] at live

end Seeker.Loader244
