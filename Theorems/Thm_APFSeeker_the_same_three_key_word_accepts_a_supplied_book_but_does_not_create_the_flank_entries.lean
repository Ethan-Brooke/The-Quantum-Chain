/-
APF Foundation Ledger — private research, Seeker 200
name: APFSeeker_the_same_three_key_word_accepts_a_supplied_book_but_does_not_create_the_flank_entries
title: Replay of the exact serving word with arbitrary supplied entries distinguishes full task success from the designated carrier
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 199 and 145, the original pair book, native clocks and word grammar, APFOne.OneParity.
statement: Replay of the exact serving word with arbitrary supplied entries distinguishes full task success from the designated carrier. Original supplied receiver only.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_after_the_original_word_any_other_home_task_holds_exactly_when_its_address_was_supplied

set_option autoImplicit false

namespace Seeker.Clock200

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond)
open APFPaper6.MarkGrid (ahead behind)
open APFOne APFOne.TurnWriter APFOne.OccupiedFlight
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Pair083 (named83)
open Seeker.Derivation (flatCut flatWrite flatFinish sameWord)

open Seeker.Neighbors199 (six original)

theorem otherEntry {C : NNReal} {hr : Respects C} {p q : V3} {s : Room}
    (ne : q ≠ p) (hit : s.1.1 (pairKey q) = true) :
    Seeker.Return.cls C s ≠ (alignTwo C hr p).carrier := by
  intro eq
  have same := congrArg ((Retarget.tasks C hr gTwo).symm (dGridTwo q)).val eq
  change s.1.1 (pairKey q) = decide (pairKey q = pairKey p) at same
  have different : pairKey q ≠ pairKey p := by simp [pairKey,TiedGrid.pairRec,ne]
  rw [hit,decide_eq_false different] at same
  contradiction

theorem preloading (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (B : TiedGrid.Rc → Bool) :
    let x : Room := ((B,(launch b).1.2),(launch b).2)
    ∃ z : Room, Executes step Coupling.trial x z ∧ InClass C gTwo x ⟨gTwo,Coupling.trial⟩ ∧
      servedAt C hr site z ∧
      (∀ p, servedAt C hr p z ↔ p = site ∨ B (pairKey p) = true) ∧
      (∀ p, p ≠ site → B (pairKey p) = true →
        Seeker.Return.cls C z ≠ (alignTwo C hr site).carrier) ∧
      charge Coupling.trial = keys ∧ (∀ ε : NNReal, Seeker.Price086.bill86 ε Coupling.trial = 3 * ε) ∧
      ∀ {h : Ctx} (u : Word Fr gTwo h), InClass C gTwo x ⟨h,Coupling.trial.append u⟩ ↔
        (∃ t, Executes step u z t) ∧ calibration gTwo (keys ∪ charge u) ≤ cap C gTwo := by
  intro x
  let a : Room := ((B,(six b).1.2),(six b).2)
  let w := act (writer site) a
  let z := ServingMotion.finish w
  have pre : Executes step Coupling.motion x a :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,
      _,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,rfl⟩
  have h := original C hc hr b
  have write : step gTwo gTwo (writer site) a w := ⟨h.2.2.1.1,rfl⟩
  have booked : w.1.1 (pairKey site) = true := by
    change Function.update B (pairKey site) true (pairKey site) = true
    exact Function.update_self ..
  have run : Executes step Coupling.trial x z :=
    (executes_append step Coupling.motion (writeServe site) x z).mpr
      ⟨a,pre,w,write,(ServingMotion.executes_iff site _ _).mpr ⟨booked,rfl⟩⟩
  have t := serviceBook run C hr
  have c := h.2.2.2
  refine ⟨z,run,⟨⟨_,run⟩,c.2.1.2⟩,(t site).mpr (Or.inl rfl),t,?_,c.2.2.2.1,
    c.2.2.2.2.1,fun u => Seeker.Ring109.suffixAfterThreeKeys C _ run Coupling.cost.2.1 u⟩
  intro p ne present
  exact otherEntry ne (needsBook ((t p).mpr (Or.inr present)))

end Seeker.Clock200
