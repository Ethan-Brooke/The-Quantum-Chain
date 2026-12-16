/-
APF Foundation Ledger — private research, Seeker 199
name: APFSeeker_the_two_rows_together_distinguish_the_lost_members_even_after_a_common_turn
title: No one choice of a member can represent both histories even after injective common changes of coordinates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib 500, Part 10, Seeker 091, 138 and 198, the original B06 launch and cyclic tick.
statement: No one choice of a member can represent both histories even after injective common changes of coordinates. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_sixth_tick_has_disjoint_canceling_pairs_on_the_two_original_launches

set_option autoImplicit false

namespace Seeker.Neighbors199

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWays (Joint2)
open APFPaper6.TwoWaysGrid (JField tickSecond zeroJ)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)
open APFSib.Undoing (Raw famSum splitA splitB)
open APFSib.Links (trueFrom)

theorem sideBySide {b : Bool} {j : Joint2} (h : belongs b j) :
    equalRows j ↔ b = true := by
  cases b <;> rcases h with rfl|rfl <;> unfold equalRows <;> decide +kernel

theorem transformed {b : Bool} {j : Joint2} (h : belongs b j)
    (f : Num4 → Num4) (inj : Function.Injective f) :
    equalRows (f j.1,f j.2) ↔ b = true :=
  inj.eq_iff.trans (sideBySide h)

theorem incompatible {j k : Joint2} (hj : belongs false j) (hk : belongs true k)
    (f g : Num4 → Num4) (hf : Function.Injective f) (hg : Function.Injective g) :
    (f j.1,f j.2) ≠ (g k.1,g k.2) := by
  have a := (transformed hk g hg).mpr rfl
  intro e
  rw [← e] at a
  exact Bool.false_ne_true ((transformed hj f hf).mp a)

theorem cannotSelect {α : Type} (observe : Bool → α) (same : observe false = observe true) :
    ¬ ∃ d : α → Joint2, ∀ b, ∃ j, belongs b j ∧
      ∃ f : Num4 → Num4, Function.Injective f ∧ d (observe b) = (f j.1,f j.2) := by
  rintro ⟨d,h⟩
  obtain ⟨j,hj,f,hf,e⟩ := h false
  obtain ⟨k,hk,g,hg,r⟩ := h true
  exact incompatible hj hk f g hf hg (e.symm.trans ((congrArg d same).trans r))

theorem noMember {α : Type} (observe : Bool → α) (same : observe false = observe true) :
    ¬ ∃ d : α → Joint2, ∀ b, belongs b (d (observe b)) := by
  rintro ⟨d,h⟩
  exact cannotSelect observe same ⟨d,fun b => ⟨_,h b,id,Function.injective_id,rfl⟩⟩

theorem noLocalSelection :
    ¬ ∃ d : Joint2 → Joint2, ∀ b, belongs b (d ((six b).1.2 site dark)) :=
  noMember _ ((atZero false).1.trans (atZero true).1.symm)

end Seeker.Neighbors199
