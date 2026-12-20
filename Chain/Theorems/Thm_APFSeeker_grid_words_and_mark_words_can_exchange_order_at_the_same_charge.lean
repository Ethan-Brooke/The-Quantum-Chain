/-
APF Foundation Ledger — private research, Seeker 264
name: APFSeeker_grid_words_and_mark_words_can_exchange_order_at_the_same_charge
title: Exchanging a grid word with a mark word preserves every endpoint and the entire resource union
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on sign synchronization, APFOne, Gate258, Write259 and Probe262.
statement: Exchanging a grid word with a mark word preserves every endpoint and the entire resource union. Supplied original world and source. The two clock positions are offered.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_OneKnockAcrossOneFlightAtTheOriginalReceiver

set_option autoImplicit false

namespace Seeker.Order264

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open Seeker.Derivation (sameWord)
open Seeker.Past245 (W)
open Seeker.Knock132 (nativeWord after)
open Seeker.Contact249 (choose upper)
open Seeker.Past245 (twiceHere)
open Seeker.Timing247 (onset captured)
open Seeker.Arrival255 (src delay later)
open Seeker.Start256 (pause atTime savedBit watch remaining splitAfter)
open Seeker.Gate258 (lead arrive agrees)
open Seeker.Write259 (cleared focused)
open Seeker.Probe262 (gate ask spent)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.FieldLap130 (lap)
open Seeker.Match128 (six)

theorem swapBlocks {a a' : GCtx} {b b' : MCtx}
    (u : Word TiedGrid.Fr a a') (v : Word APFMark.Words.Fr b b') :
    (∀ (x : St (a,b)) (y : St (a',b')), Executes step ((liftGrid b u).append (liftMarks a' v)) x y ↔
      Executes step ((liftMarks a v).append (liftGrid b' u)) x y) ∧
    charge ((liftGrid b u).append (liftMarks a' v)) =
      charge ((liftMarks a v).append (liftGrid b' u)) := by
  constructor
  · intro x y
    rw [executes_append,executes_append]
    constructor
    · rintro ⟨z,p,q⟩
      obtain ⟨gu,gm⟩ := (a_grid_word_runs_in_the_one_world_exactly_as_alone b u x.2 x.1 z).mp p
      obtain ⟨mv,mg⟩ := (a_marks_word_runs_in_the_one_world_exactly_as_alone a' v z.1 z.2 y).mp q
      refine ⟨(x.1,y.2),?_,?_⟩
      · apply (a_marks_word_runs_in_the_one_world_exactly_as_alone a v x.1 x.2 _).mpr
        exact ⟨gm ▸ mv,rfl⟩
      · apply (a_grid_word_runs_in_the_one_world_exactly_as_alone b' u y.2 x.1 y).mpr
        exact ⟨mg.symm ▸ gu,rfl⟩
    · rintro ⟨z,p,q⟩
      obtain ⟨mv,mg⟩ := (a_marks_word_runs_in_the_one_world_exactly_as_alone a v x.1 x.2 z).mp p
      obtain ⟨gu,gm⟩ := (a_grid_word_runs_in_the_one_world_exactly_as_alone b' u z.2 z.1 y).mp q
      refine ⟨(y.1,x.2),?_,?_⟩
      · apply (a_grid_word_runs_in_the_one_world_exactly_as_alone b u x.2 x.1 _).mpr
        exact ⟨mg ▸ gu,rfl⟩
      · apply (a_marks_word_runs_in_the_one_world_exactly_as_alone a' v y.1 x.2 y).mpr
        exact ⟨gm.symm ▸ mv,rfl⟩
  · rw [charge_append,charge_append]
    unfold charge
    rw [a_carried_grid_word_keeps_what_it_keeps_alone,
      a_carried_marks_word_keeps_what_it_keeps_alone,
      a_carried_marks_word_keeps_what_it_keeps_alone,
      a_carried_grid_word_keeps_what_it_keeps_alone,Finset.union_comm]

theorem paidSwap {a a' : GCtx} {b b' : MCtx} {g : Ctx}
    (u : Word TiedGrid.Fr a a') (v : Word APFMark.Words.Fr b b')
    (p : Word Fr gTwo (a,b)) (q : Word Fr (a',b') g) (x : Room) (C : NNReal) :
    let f := (p.append ((liftGrid b u).append (liftMarks a' v))).append q
    let h := (p.append ((liftMarks a v).append (liftGrid b' u))).append q
    (∀ z, Executes step f x z ↔ Executes step h x z) ∧ charge f = charge h ∧
    (InClass C gTwo x ⟨g,f⟩ ↔ InClass C gTwo x ⟨g,h⟩) := by
  intro f h
  have e : ∀ z, Executes step f x z ↔ Executes step h x z := by
    intro z
    simp only [f,h,executes_append,(swapBlocks u v).1]
  have k : charge f = charge h := by
    unfold f h
    rw [charge_append,charge_append,(swapBlocks u v).2]
    simp only [charge_append]
  refine ⟨e,k,?_⟩
  change ((∃ z, Executes step f x z) ∧ calibration gTwo (charge f) ≤ _) ↔
    ((∃ z, Executes step h x z) ∧ calibration gTwo (charge h) ≤ _)
  simp only [e,k]

end Seeker.Order264
