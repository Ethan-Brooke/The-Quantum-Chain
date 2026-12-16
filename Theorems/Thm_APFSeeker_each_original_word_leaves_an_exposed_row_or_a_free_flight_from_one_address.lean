/-
APF Foundation Ledger — private research, Seeker 209
name: APFSeeker_each_original_word_leaves_an_exposed_row_or_a_free_flight_from_one_address
title: Every original word from a made pair has an exposed row or is a second flight from a one-place making
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 510, Builder 760, Seeker 102 and 138. The original APFOne fragment semantics.
statement: Every original word from a made pair has an exposed row or is a second flight from a one-place making. Scope is the specified raw field and the original word grammar.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_other_way_and_the_common_turn_keep_the_exposed_column

set_option autoImplicit false

namespace Seeker.Mirror209

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField zeroJ tickFirst tickSecond onlyAtJ gainPair swapJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open Seeker.Coupling (height neighbors)

open TwoWaysGrid (madeFirstF madeSecondF)

theorem firstReset (p : V3) (b : Bool) (F : JField) : thin (flip (madeFirstF p b F)) := by
  refine ⟨p,b,?_,?_⟩
  · intro q v ne; simp [flip,madeFirstF,ne,zeroJ,swapJ]
  · intro q; cases b <;> simp [flip,madeFirstF,column,TwoWays.gainFirst,swapJ]

theorem secondReset (q : V3) (b : Bool) (F : JField) : thin (madeSecondF q b F) := by
  refine ⟨q,b,?_,?_⟩
  · intro p v ne; simp [madeSecondF,ne]
  · intro p; cases b <;> simp [madeSecondF,column,TwoWays.gainSecond,MarkWorld.partOn]

theorem next2 {k : Fin 3} {F : JField} (a : form k F) : form (k+1) (tickSecond (k+1) F) := by
  rcases a with h|h|h
  · exact Or.inl (passRim h _)
  · exact Or.inr (Or.inl (passThin h _))
  · exact Or.inr (Or.inr (.more h))

theorem next1 {k : Fin 3} {F : JField} (a : form k F) (j : Fin 3) : form k (tickFirst j F) := by
  rcases a with h|h|h
  · exact Or.inl (nextRim h _)
  · exact Or.inl (sideStep h _)
  induction h with
  | side k s => exact Or.inr (Or.inr (.side k (passThin s j)))
  | pair k p q b J =>
    apply Or.inl
    rw [swap1,flipPair]
    exact pairStep _ _ _ _ _
  | more _ ih => rw [ticks]; exact next2 ih

theorem rotated {k : Fin 3} {F : JField} (a : form k F) : form k (turnField F) := by
  rcases a with h|h|h
  · apply Or.inl; rw [turnFlip]; exact turnRim h
  · apply Or.inr; apply Or.inl; rw [turnFlip]; exact turnThin h
  apply Or.inr; apply Or.inr
  induction h with
  | side k s => exact .side k (turnThin s)
  | pair k p q b J => rw [turnPair]; exact .pair k p q b _
  | more _ ih => rw [turnTick]; exact .more ih

theorem stable {g h : Ctx} (f : Fr g h) (x : St g) (s : form g.1.2 x.1.2) :
    form h.1.2 (act f x).1.2 := by
  cases f with
  | marks _ _ => exact s
  | knockBoth _ => exact rotated s
  | grid _ f =>
    cases f with
    | rd _ _ _ => exact s
    | rdPair _ _ => exact s
    | mk w p b =>
      cases w
      · exact Or.inr (Or.inr (.side _ (secondReset p b _)))
      · exact Or.inr (Or.inl (firstReset p b _))
    | mkPair p b => exact Or.inr (Or.inr (.pair _ p p b _))
    | tick1 => exact next1 s _
    | tick2 => exact next2 s

theorem along {g h : Ctx} {x : St g} {y : St h} (w : Word Fr g h)
    (e : Executes step w x y) (s : form g.1.2 x.1.2) : form h.1.2 y.1.2 := by
  induction w with
  | nil _ => cases e; exact s
  | cons f _ ih =>
    obtain ⟨_,⟨_,rfl⟩,tail⟩ := e
    exact ih tail (stable f _ s)

end Seeker.Mirror209
