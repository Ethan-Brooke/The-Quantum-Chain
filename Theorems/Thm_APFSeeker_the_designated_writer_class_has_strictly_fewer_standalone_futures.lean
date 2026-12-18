/-
APF Foundation Ledger — private research, Seeker 265
name: APFSeeker_the_designated_writer_class_has_strictly_fewer_standalone_futures
title: The same one way implication holds at the writer and the original standalone continuation class is strictly smaller
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Fork240, Source242, Home263 and Order264.
statement: The same one way implication holds at the writer and the original standalone continuation class is strictly smaller. Supplied original world and source. The source and the two approach lengths are given.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_whole_spent_union_preserves_the_inclusion_and_all_old_key_answers

set_option autoImplicit false

namespace Seeker.Next265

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

theorem atWriter {g : Ctx} (m : Memory) (w : Word Fr gTwo g) :
    let a := written (start m true false)
    let b := written (start m false false)
    (can w a → can w b) ∧ (charge w ⊆ keys → can w b → can w a) := by
  intro a b
  have mem (t : Bool) : (written (start m t false)).2 = Pair083.named83 := rfl
  have k : kept a b := ⟨(Order264.sameKept m).1,(mem true).trans (mem false).symm⟩
  obtain ⟨v,nz,h⟩ := conjugateSum m
  constructor
  · apply weighted w a b (Source242.partner 0 b) (3,0) (-2,2) v
      (by decide) (by decide) nz (charge w) (Finset.Subset.refl _) _ k h
    intro l u _
    exact (Source242.everyWord 0 u _).symm
  · intro p
    apply weighted w b a (flip a) (4,0) (-4,1) (-2,2)
      (by decide) (by decide) (by decide) keys p _ ⟨k.1.symm,k.2.symm⟩ (reflectSum m)
    intro l u pay
    exact Fork240.oldOnly u _ _ pay rfl rfl rfl

/-- This is the standalone B01 test at the written room. Payment starting
from the source is a different predicate. -/
theorem strict (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (m : Memory) :
    let a := written (start m true false)
    let b := written (start m false false)
    (∀ u, InClass C gTwo a u → InClass C gTwo b u) ∧
    ¬ (∀ u, InClass C gTwo b u → InClass C gTwo a u) := by
  intro a b
  have f : ∀ u, InClass C gTwo a u → InClass C gTwo b u :=
    fun u p => ⟨(atWriter m u.2).1 p.1,p.2⟩
  refine ⟨f,?_⟩
  intro back
  have e : InClass C gTwo a = InClass C gTwo b :=
    funext fun u => propext ⟨f u,back u⟩
  have same : cls C b = cls C a := Quot.sound e.symm
  have ha := (served C hc hr m true true).2.2.2.2.2.2.2.mpr rfl
  have hb := (served C hc hr m false false).2.2.2.2.2.2.2
  exact (show false ≠ true by decide) (hb.mp (same.trans ha))

end Seeker.Next265
