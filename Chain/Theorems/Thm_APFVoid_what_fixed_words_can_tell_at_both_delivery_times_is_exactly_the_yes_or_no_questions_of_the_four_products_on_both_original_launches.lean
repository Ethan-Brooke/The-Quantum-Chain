/-
name: APFVoid_what_fixed_words_can_tell_at_both_delivery_times_is_exactly_the_yes_or_no_questions_of_the_four_products_on_both_original_launches
title: What fixed words can tell at both delivery times is exactly the yes-or-no questions of the four products, on both original launches
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. bothTests: one final word for each delivery time, the later one the same for either member, tells any yes or no of the product. A yes is three epsilon for the whole trial.
 2. exactly, original: a yes or no can be told at both times exactly when it is one of the product. So on both original launches.
 3. recoverCommon: one fixed wire after either knock gives all the paid futures of the earlier delivery with headings alone.
note: The observer knows which delivery time it is. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_on_booked_paid_preparations_two_deliveries_have_one_paid_future_exactly_when_their_exchange_blind_readings_agree_at_that_cut
import Theorems.Thm_APFVoid_any_yes_or_no_of_the_four_products_is_one_fixed_wire_and_one_positive_question_on_the_kept_delivery_at_three_epsilon
import Definitions.Def_APFVoid_TheDeliveryAtOnceOrAfterAKnockAndWhatAFixedFinalWordCanTellThere
import Definitions.Def_APFVoid_TheWireAndTheQuestionThatReadAnyYesOrNoOfTheLitCell

set_option autoImplicit false

namespace Astra.CommonRead316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local wireAt runAt see)

open Astra.SumKeeper316 Astra.ExchangeMates316 Astra.KnockAfterKeeper316

/-- One terminal word per observation time. The later word works for either
    choice of moving member. On every yes branch the entire trial costs 3ε. -/
theorem bothTests {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) (b : booked s) (d : Option Bool) (f : Fin 4 → Bool) :
    let test := ask (if d.isSome then f ∘ prev else f)
    (InClass C gTwo x ⟨gTwo,(deliver w d).append test⟩ ↔ f (lamp (signs s)) = true) ∧
    (f (lamp (signs s)) = true → ∀ ε, Seeker.Price086.bill86 ε ((deliver w d).append test) = 3*ε) := by
  intro test
  obtain ⟨q,g,a⟩ := atCut p d
  have bq : booked (place s d) := by unfold booked; rw [g]; exact b
  let decoder := if d.isSome then f ∘ prev else f
  have h := reads q bq decoder
  change (_ ↔ decoder (lamp (signs (place s d))) = true) ∧
    (decoder (lamp (signs (place s d))) = true → _) at h
  have corr : decoder (lamp (signs (place s d))) = f (lamp (signs s)) := by
    rw [a]
    cases d with
    | none => rfl
    | some i => exact congrArg f (oldLamp i _)
  rw [corr] at h
  exact h

theorem exactly {C : NNReal} {hr : Respects C} {x t : Room} {w : Local}
    (p : paid C hr x w t) (bt : booked t) (i : Bool) (F : Setting → Bool) :
    (readable C hr x none F ∧ readable C hr x (some i) F) ↔
      ∃ f : Fin 4 → Bool, ∀ a, F a = f (lamp a) := by
  constructor
  · rintro ⟨l,r⟩
    exact commonFactor F i (necessary p bt none F l) (necessary p bt (some i) F r)
  · rintro ⟨f,ef⟩
    have test (d : Option Bool) : readable C hr x d F := by
      refine ⟨gTwo,ask (if d.isSome then f ∘ prev else f),?_⟩
      intro v s q b
      simpa only [ef] using (bothTests q b d f).1
    exact ⟨test none,test (some i)⟩

/-- The positive and negative result above use the same two original launches. -/
theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side i : Bool) (F : Setting → Bool) :
    let x := Seeker.Source241.initial (Astra.Launch316.realInput side)
    (readable C hr x none F ∧ readable C hr x (some i) F) ↔
      ∃ f : Fin 4 → Bool, ∀ a, F a = f (lamp a) := by
  intro x
  let t : ℤ := if side then -1 else 1
  have start : paid C hr x Seeker.Domain089.serveThenSettle89
      (Seeker.Domain089.afterService89 Seeker.Pair083.named83) := (Astra.Launch316.launch C hc hr t 0 (-t) 0).2
  exact exactly start originalBook i F

private theorem rewindBits : ∀ (i : Bool) (s : Setting) (j : Fin 18),
    (gate false 3 0 j).eval (bit true (move i s).1 (move i s).2) = bit false s.1 s.2 j := by
  decide +kernel

/-- One fixed wire directly on the enhanced keeper returns the full operational
    profile of the earlier four-heading delivery after either native knock. -/
theorem recoverCommon {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}
    (p : paid C hr x w s) (b : booked s) (i : Bool) :
    let v := (deliver w (some i)).append (wireAt (wire false 3 0))
    (∀ ε, Seeker.Price086.bill86 ε v = 3*ε) ∧ futures C x v (watched false w) := by
  intro v
  obtain ⟨q,g,a⟩ := atCut p (some i)
  have bq : booked (place s (some i)) := by unfold booked; rw [g]; exact b
  have late := Seeker.Meet317.applyWire (funded q bq true).1 (wire false 3 0) (fun _ => rfl)
  have earlyPaid := (funded p b false).1
  refine ⟨late.2.2.2.2.1,?_⟩
  have agree : ReturnTest.agrees
      (runAt (wire false 3 0) (endRoom true (place s (some i)))) (endRoom false s) := by
    refine ⟨g,?_,?_⟩
    · intro j; fin_cases j <;> rfl
    intro j
    change see _ (gate false 3 0 j).expr = _
    rw [interpretation]
    have vals := funext (keptBits q bq true)
    have l := congrArg (fun v => (gate false 3 0 j).eval v) vals
    have m := rewindBits i (signs s) j
    rw [show move i (signs s) = signs (place s (some i)) from a.symm] at m
    exact l.trans (m.trans (keptBits p b false j).symm)
  intro k test
  exact (late.2.2.2.2.2 test).trans ((and_congr (Seeker.Return297.moves test agree).2 Iff.rfl).trans
    (earlyPaid.2.2.2.2.2 test).symm)

end Astra.CommonRead316
