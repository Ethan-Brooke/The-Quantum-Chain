/-
name: APFAuditor_if_the_seconds_knock_and_the_changing_over_each_act_on_a_one_ring_answer_by_a_fixed_turn_the_changing_over_does_nothing_and_the_answer_is_the_product
title: If the second's knock and the changing over each act on a one-ring answer by a fixed turn, the changing over does nothing and the answer is the product
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 237, 21 December 2026, Closet auditor/237, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. commute, memberMove: turns of one ring commute, so the changing over is no turn at all, and a knock of either member does the same.
 2. value566, handed, handInj: the answer is the start turned by the sum, forward or back; it is faithful if two knocks are told from none.
 3. answer566: then it has the classes of the product, and passes the series after one change of names.
 4. rawFails566: a backward one does not pass as it stands.
note: It proves again, more shortly, what builder 566 had. That a member's hold acts on the answer is a premise about the world (record 222). P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_AOneRingAnswerOnWhichTheSecondsKnockAndTheChangingOverActByFixedTurns
import Theorems.Thm_APFAuditor_on_the_original_trial_the_native_exchange_put_between_the_two_members_knocks_gives_the_product_and_put_after_them_keeps_all_sixteen_pairs_at_one_price
import Definitions.Def_APFAuditor_TheRelayOfTheFirstMembersSettingBeforeTheSecondsKnocksOnTheOriginalTrial

set_option autoImplicit false

namespace Seeker.Audit237

open Seeker.Cancel321

open Seeker.Effects321 Seeker.Duty321

open Seeker.Trial320

open Seeker.Other319 (mirror lead)

open Seeker.Serial319 (fine doubleRoom doubleWord)

open Seeker.Pack320 Seeker.Meet317

open Seeker.Close318

open APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Sheet222 Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Prediction312 Seeker.Odds313 Seeker.Refine314 Seeker.Serial315 Seeker.Certain316

open Seeker.Reuse116 (remaining)

open Seeker.Families090 (cellTest90)

open Astra.RecordRefinement316 Astra.Apparatus316

open APFSib.JointSheets

open Seeker.Frame194 (swapCtx exchangeRoom)

variable {t : Room} {v : Offer}

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Offer}

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf)

open APFOne.OccupiedFlight (charge charge_append)

open APFOccupant.AnyRings APFOccupant.RingWords

open Seeker.Domain089 (context89 family89 afterService89 serveThenSettle89)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open APFPaper5.K1.SideAndRing (held)

open APFOne.TurnWriter

open APFOne.FirstPairRecord (start)

open APFOne.TicksBeforePair (site)

open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)

open Seeker.Pair083 (named83)

open Seeker.Return (cls satisfies)

open Seeker.Price086 (bill86)

variable {y : Room}

open Whole335 Cycle326 Contact326

open Audit236

variable {u : Offer} {F : Receiver}

open Seeker.Fifth321 (oldBit)

theorem commute (d e z : Signs) :
    advance e (advance d z) = advance d (advance e z) := by
  unfold advance
  rw [← Function.iterate_add_apply,← Function.iterate_add_apply,Nat.add_comm]

theorem memberMove {R : Pattern → Signs} {d e : Signs} (h : carries R d e) :
    e = base ∧ (∀ a b, R (b,a) = R (a,b)) ∧
    (∀ a b, R (spin a,b) = R (a,spin b)) := by
  have k := (cancelOffset e base (R rest)).mp (h.2 base base).symm
  subst e
  have sym (a b : Signs) : R (b,a) = R (a,b) := h.2 a b
  exact ⟨rfl,sym,fun a b => (sym b (spin a)).trans
    ((h.1 b a).trans ((congrArg (advance d) (sym a b)).trans (h.1 a b).symm))⟩

theorem value566 {R : Pattern → Signs} {d e : Signs} (h : carries R d e) (a : Pattern) :
    R a = unfoldRing d (R rest) (phase a) := by
  have k : ∀ n b, R (spin^[n] base,b) = R (base,spin^[n] b) := by
    intro n
    induction n with
    | zero => intro b; rfl
    | succ n ih =>
      intro b
      rw [Function.iterate_succ_apply', (memberMove h).2.2, ih, Function.iterate_succ_apply]
  have l : ∀ n, R (base,spin^[n] base) = (advance d)^[n] (R rest) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',h.1,ih,Function.iterate_succ_apply']
  have v := k (Six335.count a.1) a.2
  rw [Feed335.place] at v
  have j : spin^[Six335.count a.1] a.2 = phase a := by
    rcases a with ⟨⟨i,j⟩,m,n⟩
    cases i <;> cases j <;> cases m <;> cases n <;> decide
  rw [j] at v
  have z := l (Six335.count (phase a))
  rw [Feed335.place] at z
  exact v.trans z

theorem handed (d z : Signs) (g : unfoldRing d z Cycle326.two ≠ z) :
    d = Cycle326.one ∨ d = Cycle326.three := by
  rcases d with ⟨a,b⟩
  rcases z with ⟨i,j⟩
  revert g
  cases a <;> cases b <;> cases i <;> cases j <;> decide

theorem handInj (d z a b : Signs) (h : d = Cycle326.one ∨ d = Cycle326.three) :
    unfoldRing d z a = unfoldRing d z b ↔ a = b := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  rcases z with ⟨m,n⟩
  rcases h with rfl|rfl <;> cases i <;> cases j <;> cases k <;> cases l <;>
    cases m <;> cases n <;> decide

theorem answer566 {R : Pattern → Signs} {d e : Signs} (h : carries R d e)
    (g : R (base,Cycle326.two) ≠ R rest) :
    e = base ∧ (d = Cycle326.one ∨ d = Cycle326.three) ∧
    (∀ a b, R a = R b ↔ productReading (array a) = productReading (array b)) ∧
    ∃ A : Label, clocked (A ∘ (fun a => (base,R a))) := by
  have z := value566 h (base,Cycle326.two)
  rw [rightRow] at z
  have t := handed d (R rest) (fun b => g (z.trans b))
  have m (a b : Pattern) : R a = R b ↔ productReading (array a) = productReading (array b) := by
    rw [value566 h a,value566 h b,← viaPhase]
    exact handInj d _ _ _ t
  refine ⟨(memberMove h).1,t,m,(iffClock _).mp ?_⟩
  intro a b
  exact ⟨fun eq => (m a b).mp (congrArg Prod.snd eq),
    fun eq => congrArg (fun z => (base,z)) ((m a b).mpr eq)⟩

theorem rawFails566 :
    carries (fun a => (backwards a).2) Cycle326.three base ∧
    (backwards (base,Cycle326.two)).2 ≠ (backwards rest).2 ∧
    ¬ clocked backwards := by
  refine ⟨⟨?_,?_⟩,by decide,reverseLabel.2⟩ <;> intro a b <;>
    rcases a with ⟨i,j⟩ <;> rcases b with ⟨k,l⟩ <;>
    cases i <;> cases j <;> cases k <;> cases l <;> decide

end Seeker.Audit237
