/-
name: APFVoid_any_yes_or_no_of_the_four_products_is_one_fixed_wire_and_one_positive_question_on_the_kept_delivery_at_three_epsilon
title: Any yes or no of the four products is one fixed wire and one positive question on the kept delivery, at three epsilon
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. askTruth: a gate made of the lit cells reads any yes or no of the lit cell.
 2. reads: after the kept delivery, the word with that wire and one question runs exactly when the answer is yes, and its whole bill is then three epsilon.
note: A no does not run and leaves no record. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheWireAndTheQuestionThatReadAnyYesOrNoOfTheLitCell
import Theorems.Thm_APFVoid_what_can_be_told_both_at_once_and_after_a_knock_from_an_exchange_blind_reading_is_a_label_of_the_four_products_and_the_two_cuts_give_the_array
import Definitions.Def_APFVoid_TheLitHeadingCellOfTwoSignPairsAKnockOfEitherAndTheExchangeBlindKey

set_option autoImplicit false

namespace Astra.CommonRead316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead see wireAt runAt)

open Astra.SumKeeper316 Astra.ExchangeMates316 Astra.KnockAfterKeeper316

theorem askTruth (f : Fin 4 → Bool) (a : Setting) :
    (askGate f).eval (bit true a.1 a.2) = f (lamp a) := by
  have tab : f = ![f 0, f 1, f 2, f 3] := by funext j; fin_cases j <;> rfl
  have h : ∀ (v w x y : Bool) (s : Setting),
    (askGate ![v,w,x,y]).eval (bit true s.1 s.2) = (![v,w,x,y] : Fin 4 → Bool) (lamp s) := by
      decide +kernel
  simpa only [← tab] using h (f 0) (f 1) (f 2) (f 3) a

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem reads (p : paid C hr x w s) (b : booked s) (f : Fin 4 → Bool) :
    let prefixW := watched true w
    (InClass C gTwo x ⟨gTwo,prefixW.append (ask f)⟩ ↔ f (lamp (signAt s 0,signAt s 1)) = true) ∧
    (f (lamp (signAt s 0,signAt s 1)) = true →
      ∀ ε, Seeker.Price086.bill86 ε (prefixW.append (ask f)) = 3*ε) := by
  intro prefixW
  let z := runAt (panel f) (endRoom true s)
  have q := Seeker.Meet317.applyWire (funded p b true).1 (panel f) (fun _ => rfl)
  have values : (fun j : Fin 18 => value ((endRoom true s).2.2 j)) = bit true (signAt s 0) (signAt s 1) :=
    funext (keptBits p b true)
  have bitAt : value (z.2.2 0) = f (lamp (signAt s 0,signAt s 1)) := by
    change see (endRoom true s) (askGate f).expr = _
    rw [interpretation]
    exact (congrArg (fun v : Fin 18 → Bool => (askGate f).eval v) values).trans
      (askTruth f (signAt s 0, signAt s 1))
  have test := Seeker.Cells151.readIff (.inr (0 : Fin 18)) z
  have yes (ok : f (lamp (signAt s 0,signAt s 1)) = true) :=
    Seeker.Meet317.attach q (Astra.RawCrossed316.query 0) z.2
      ((test z).mpr ⟨bitAt.trans ok,rfl⟩) (fun _ => rfl)
      (Seeker.Cells151.cost (.inr (0 : Fin 18)))
  dsimp only [prefixW,ask]
  simp only [← Word.append_assoc]
  constructor
  · refine ⟨?_,fun ok => (yes ok).2.1⟩
    intro adm
    obtain ⟨⟨fin,go⟩,_⟩ := (q.2.2.2.2.2 _).mp adm
    exact bitAt.symm.trans ((test fin).mp go).1
  · exact fun ok => (yes ok).2.2.2.2.1

end Astra.CommonRead316
