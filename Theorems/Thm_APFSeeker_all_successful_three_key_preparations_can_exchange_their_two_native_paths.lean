/-
APF Foundation Ledger — private research, Seeker 261
name: APFSeeker_all_successful_three_key_preparations_can_exchange_their_two_native_paths
title: Every pair of served prefixes using only the original keys gives two complete reordered runs
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation words, Paper 5 Supplement v7.33, APFOne, APFMark.Words, CornerScalar, Start256, Gate258 and Feed260.
statement: Every pair of served prefixes using only the original keys gives two complete reordered runs. Original supplied world. Native words with their actual reads and spent sets. No scheduler axiom.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_actual_writer_and_keeper_transport_the_common_phase_in_both_directions
import Theorems.Thm_APFSeeker_the_same_crossed_room_is_reached_with_every_mark_read_before_the_grid_path
import Definitions.Def_APFSeeker_ContactTurnAndTiming261

set_option autoImplicit false

namespace Seeker.Cross261

open APFPaper1.Continuation APFPaper6 APFOne
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.RingTest (D rev)
open Seeker.Five097 (canonical97)
open Seeker.Fork240 (ready history)
open Seeker.Source241 (reaches)
open Seeker.Knock132 (nativeWord)
open Seeker.Past245
open Seeker.Arrival255 (src oneHeading)
open Seeker.Gate258 (mix)
open Seeker.Source241 (written)
open Seeker.Return (cls satisfies)
open Seeker.Write259 (focused)
open APFOne.CornerScalar (state field joint num)
open APFPaper6.TwoWaysGrid (JField)
open APFPaper6.TurnRule3 (Num4)

theorem finishRun (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) {x a : Room}
    (w : W) (s : served C hr x w a) : complete C hr x w a :=
  ⟨s,withTrial C hc hr w s.1 s.2.1 s.2.2⟩

theorem exchangeFull (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    {x y a b : Room} {u v : W} (gu : served C hr x u a) (mv : served C hr y v b) :
    ∃ z : Room, z.1.1 = a.1.1 ∧ z.2 = b.2 ∧ balance u v a b z ∧
      cls C z = cls C (mix a b) ∧ (turns u = turns v → z = mix a b) ∧
      complete C hr (mix x y) (splice u v) z ∧
      complete C hr (mix x y) ((markPath gTwo.1 v).append (gridPath gTwo.2 u)) z := by
  obtain ⟨z,p,k,t,h,e⟩ := exchange u v gu.1 mv.1
  have r := mixLaunch C hc hr a b gu.2.2 mv.2.2
  have b1 := rotateLaunch C hc hr (mix a b) (turns v) r
  have eq : spin (turns u) z = spin (turns v) (mix a b) := h
  rw [← eq] at b1
  have a1 := unrotate C hc hr z (turns u) b1
  have small : charge (splice u v) ⊆ keys :=
    Finset.Subset.trans (ledger u v).2.1 (Finset.union_subset gu.2.1 mv.2.1)
  obtain ⟨_,_,q,c⟩ := marksFirst u v gu.1 mv.1 p
  have small2 : charge ((markPath gTwo.1 v).append (gridPath gTwo.2 u)) ⊆ keys := by
    rw [c]
    exact small
  exact ⟨z,k,t,h,(profile C (u := u) (v := v) (a := a) (b := b) (z := z) h).1,e,
    finishRun C hc hr (splice u v) ⟨p,small,a1⟩,
    finishRun C hc hr ((markPath gTwo.1 v).append (gridPath gTwo.2 u)) ⟨q,small2,a1⟩⟩

theorem fixedSource (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (d e f : D)
    {u v : W} {a b : Room}
    (gu : served C hr (src (canonical97 d e)) u a)
    (mv : served C hr (src (canonical97 d f)) v b) :
    ∃ z, z.1.1 = a.1.1 ∧ z.2 = b.2 ∧ balance u v a b z ∧
      (turns u = turns v → z = mix a b) ∧
      complete C hr (src (canonical97 d f)) ((markPath gTwo.1 v).append (gridPath gTwo.2 u)) z := by
  obtain ⟨z,k,t,h,_,eq,_,c⟩ := exchangeFull C hc hr gu mv
  have p : mix (src (canonical97 d e)) (src (canonical97 d f)) = src (canonical97 d f) :=
    Prod.ext (Gate258.inputGrid (canonical97 d e) (canonical97 d f) (oneHeading d e f)) rfl
  rw [p] at c
  exact ⟨z,k,t,h,eq,c⟩

end Seeker.Cross261
