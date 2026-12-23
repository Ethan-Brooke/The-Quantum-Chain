/-
name: APFVoid_two_exchange_blind_readers_that_agree_across_a_knock_read_a_label_of_the_product_and_one_word_for_both_times_can_tell_nothing
title: Two exchange-blind readers that agree across a knock read a label of the product, and one word for both times can tell nothing
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. sixClasses: the exchange-blind reading is the same exactly for one array or the same changed over.
 2. anyReaders: if one exchange-blind reading now is another after a knock, on every setting, it is a label of the lit cell.
 3. hiddenTime: if one and the same final word must answer whether or not the knock was taken, its yes or no is constant.
note: The two readings may differ. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_what_fixed_words_can_tell_at_both_delivery_times_is_exactly_the_yes_or_no_questions_of_the_four_products_on_both_original_launches

set_option autoImplicit false

namespace Astra.CommonRead316

open APFSib.JointSheets Seeker.Keep233 Astra.ExchangeMates316

/-- On singles the six-valued enhanced keeper makes exactly the identifications
    required by transposition on raw arrays. -/
theorem sixClasses : ∀ a b : Setting,
    key a = key b ↔ array a = array b ∨ array a = (array b).transpose := by decide

private theorem sameRead {Y : Type*} (R : JointM → Y)
    (swap : ∀ a : Setting, R (array a).transpose = R (array a))
    {a b : Setting} (eq : key a = key b) : R (array a) = R (array b) := by
  rcases (sixClasses a b).mp eq with h|h
  · exact congrArg R h
  · exact (congrArg R h).trans (swap b)

/-- Even the two reading devices may differ. Both must depend only on their
    current raw array, with member exchange invisible there. -/
theorem anyReaders {Y : Type*} (R S : JointM → Y)
    (er : ∀ a : Setting, R (array a).transpose = R (array a))
    (es : ∀ a : Setting, S (array a).transpose = S (array a))
    (i : Bool) (carry : ∀ a, R (array a) = S (array (move i a))) :
    ∃ f : Fin 4 → Y, ∀ a, R (array a) = f (lamp a) := by
  apply commonFactor (fun a => R (array a)) i
  · exact fun _ _ h => sameRead R er h
  · intro a b e
    exact (carry a).trans ((sameRead S es e).trans (carry b).symm)

open LawsOfForm APFOne APFPaper1.Continuation Seeker.Self232

open Seeker.Dispatch (Room)

open Seeker.Meet317 (Local)

open Astra.SumKeeper316 Astra.KnockAfterKeeper316

/-- If the observer must use the very same suffix whether or not a turn
    occurred, it can recover only a constant fact about the original setting. -/
theorem hiddenTime {C : NNReal} {hr : Respects C} {x t : Room} {w : Local}
    (p : paid C hr x w t) (bt : booked t) (i : Bool) (F : Setting → Bool)
    {k : Ctx} (test : Word Fr gTwo k)
    (answer : ∀ (d : Option Bool), (d = none ∨ d = some i) →
      ∀ {v : Local} {s : Room}, paid C hr x v s → booked s →
        (InClass C gTwo x ⟨k,(deliver v d).append test⟩ ↔ F (signs s) = true)) :
    ∀ a b, F a = F b := by
  have can : readable C hr x none F ∧ readable C hr x (some i) F :=
    ⟨⟨k,test,answer none (Or.inl rfl)⟩,⟨k,test,answer (some i) (Or.inr rfl)⟩⟩
  obtain ⟨f,acts⟩ := (exactly p bt i F).mp can
  have one (a : Setting) : F a = F (move i a) := by
    obtain ⟨v,s,ps,g,l,r,_⟩ := sixteen p a.1 a.2
    have b : booked s := by unfold booked; rw [g]; exact bt
    obtain ⟨q,h,shift⟩ := atCut ps (some i)
    have bq : booked (place s (some i)) := by unfold booked; rw [h]; exact b
    have before := answer (some i) (Or.inr rfl) ps b
    have after' := answer none (Or.inl rfl) q bq
    have eq := Bool.eq_iff_iff.mpr (before.symm.trans after')
    change signs (place s (some i)) = move i (signs s) at shift
    rwa [shift,show signs s = a from Prod.ext l r] at eq
  have onto : ∀ (i : Bool) (j : Fin 4), ∃ a : Setting, lamp (move i a) = j := by decide
  have fixed (j : Fin 4) : f (prev j) = f j := by
    obtain ⟨a,h⟩ := onto i j
    calc
      f (prev j) = f (lamp a) := congrArg f ((congrArg prev h.symm).trans (oldLamp i a))
      _ = f (lamp (move i a)) := (acts a).symm.trans ((one a).trans (acts _))
      _ = f j := congrArg f h
  have zero (j : Fin 4) : f j = f 0 := by
    fin_cases j
    · rfl
    · exact (fixed 3).trans (fixed 0)
    · exact (fixed 1).trans ((fixed 3).trans (fixed 0))
    · exact fixed 0
  intro a b
  exact (acts a).trans ((zero _).trans ((zero _).symm.trans (acts b).symm))

end Astra.CommonRead316
