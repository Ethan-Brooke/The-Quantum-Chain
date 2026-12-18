/-
APF Foundation Ledger — private research, Seeker 270
name: APFSeeker_moving_one_home_make_to_the_finish_preserves_both_totals_and_the_entire_room
title: Book the same live home make after the keeper and even the two change totals coincide
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, original APFOne, Raw267, Balance268, Seeker 269 and Sib 594.
statement: Book the same live home make after the keeper and even the two change totals coincide. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_change_ledger_counts_the_early_make_even_at_the_same_holding_bill

set_option autoImplicit false

namespace Seeker.Persistence270

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

open Seeker.Home263 (route before toStart earlyWord)
open Seeker.Write259 (make)

theorem repeatable (x w : Room) (g : step gTwo gTwo (TurnWriter.writer site) x w) :
    Executes step make (ServingMotion.finish w) (ServingMotion.finish w) := by
  have a : gainPair false (here w) = gainPair false (here x) := by
    have t := ((WriterBoundary.writer_rule site x w).mp g).2
    rw [t]
    simp only [here,onlyAtJ,if_pos,and_self,gainPair]
  have p : w.1.1 Write259.key = true := by
    rw [((WriterBoundary.writer_rule site x w).mp g).2]
    change Function.update x.1.1 Write259.key true Write259.key = true
    simp
  have l : onlyAtJ site site (gainPair false (here w)) = w.1.2 := by
    rw [a]
    exact (congrArg (fun z : Room => z.1.2) ((WriterBoundary.writer_rule site x w).mp g).2).symm
  have yes : gainPair false (here w) ≠ zeroJ := by
    rw [a]
    exact ((WriterBoundary.writer_rule site _ _).mp g).1
  refine ⟨ServingMotion.finish w,(WriterBoundary.writer_rule site _ _).mpr ⟨yes,?_⟩,rfl⟩
  change ServingMotion.finish w = ((Function.update w.1.1 Write259.key true,
    onlyAtJ site site (gainPair false (here w))),(ServingMotion.finish w).2)
  rw [l,← p,Function.update_eq_self]
  rfl

theorem sameTotals (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let a := (route m true false).append make
    let b := route m true true
    let f := ready (start m true false)
    cls C (incoming m true false) ≠ cls C (incoming m true true) ∧
    changeCount gTwo a = changeCount gTwo b ∧ charge a = charge b ∧
    history C hr (src m) a f keys 3 ∧ history C hr (src m) b f keys 3 ∧
    InClass C gTwo (src m) ⟨gTwo,a⟩ ∧ InClass C gTwo (src m) ⟨gTwo,b⟩ := by
  intro a b f
  obtain ⟨_,_,_,diff,g,_,_,_,_,u,v,_⟩ := Remainder269.merge C hc hr m
  have again : Executes step make f f := repeatable _ _ g
  have ex : Executes step a (src m) f :=
    (executes_append step _ _ _ _).mpr ⟨_,u.1,again⟩
  have sub : charge make ⊆ keys := by
    rw [← Write259.price C hc hr m true,Write259.toRecord,charge_append]
    exact Finset.subset_union_right
  have cost : charge a = keys := by
    unfold a
    rw [charge_append,u.2.2.1,Finset.union_eq_left.mpr sub]
  have same : changeCount gTwo a = changeCount gTwo b := by
    unfold a b
    rw [appendCount,once,oneMore]
  have cap3 := (u.2.2.2.2.1.mp (Raw267.earlier C hc hr m false).2.2.2.2.2.2.2.2.2.2.2.1)
  have price := Relative225.price C _ _ _ ex keys cost 3 Fork240.basic
  exact ⟨diff,same,cost.trans v.2.2.1.symm,⟨ex,u.2.1,cost,price⟩,v,price.2.1.mpr cap3,
    v.2.2.2.2.1.mpr cap3⟩

theorem sameRecordSum {M : Type} [AddCommMonoid M]
    (T : {a b : Ctx} → Word Fr a b → M)
    (app : ∀ {a b c : Ctx} (u : Word Fr a b) (v : Word Fr b c),
      T (u.append v) = T u + T v)
    (empty : T (.nil gTwo) = 0) (m : Memory) :
    T ((route m true false).append make) = T (route m true true) := by
  have first : earlyWord true = make := rfl
  have last : earlyWord false = .nil gTwo := rfl
  simp only [route,toStart,before,app,first,last,empty,add_zero]
  ac_rfl

end Seeker.Persistence270
