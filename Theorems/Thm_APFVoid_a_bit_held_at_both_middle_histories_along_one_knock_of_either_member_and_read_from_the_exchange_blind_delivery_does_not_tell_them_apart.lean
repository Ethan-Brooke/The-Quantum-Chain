/-
name: APFVoid_a_bit_held_at_both_middle_histories_along_one_knock_of_either_member_and_read_from_the_exchange_blind_delivery_does_not_tell_them_apart
title: A bit held at both middle histories along one knock of either member, and read from the exchange-blind delivery, does not tell them apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. middle, nextMeet: the two middle histories have one product and different readings, and one more knock of either on each makes the readings the same.
 2. stalled: if a yes or no of the delivery tells them apart, then on just one of the two it does not cross, whichever member is knocked next.
 3. excluded: so if it is held in the installed sense at both, along steps whose first is a knock of some member, it does not tell them apart. Records may differ.
 4. bothMembers: if some one-to-one change is had on every setting by a knock of some member, a knock of either gives it, and it is a label of the lit cell.
note: That the bit is held at both along one knock is a premise. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheTwoMiddleHistoriesAndAReadingThatTheExchangeBlindDeliveryAllows
import Theorems.Thm_APFVoid_two_exchange_blind_readers_that_agree_across_a_knock_read_a_label_of_the_product_and_one_word_for_both_times_can_tell_nothing

set_option autoImplicit false

namespace Astra.HeldCross316

open LawsOfForm APFSib.Basement Astra.CommonRead316

open Astra.ExchangeMates316 (leftSign rightSign)

theorem middle : lamp east = lamp west ∧ key east ≠ key west := by decide

/-- Different lifts of the next knock may be chosen on the two branches. -/
theorem nextMeet : ∀ (a b : Setting), lamp a = lamp b → key a ≠ key b →
    ∀ i j : Bool, key (move i a) = key (move j b) := by
  decide +kernel

/-- If the disputed midpoint bit separates the histories, then exactly one entire
    branch stalls. Neither choice of the next member crosses the bit on that branch. -/
theorem stalled (F : Setting → Bool) (obs : OnDelivery F) (diff : F east ≠ F west) :
    (∀ i j, F (move i east) = F east ∧ F (move j west) = !F west) ∨
    (∀ i j, F (move i east) = !F east ∧ F (move j west) = F west) := by
  have meet (i j : Bool) := obs _ _ (nextMeet east west middle.1 middle.2 i j)
  have ew (i : Bool) : F (move i east) = F (move false east) :=
    (meet i false).trans (meet false false).symm
  have ww (j : Bool) := (meet false j).symm
  cases a : F east <;> cases b : F west <;> cases c : F (move false east) <;>
    simp_all

private theorem crosses {F : Setting → Bool} {Rec : Type*}
    {allows : Rec → Setting → Prop} {K : Finset Rec} {step : Setting → Setting} {a : Setting}
    (h : HeldOnD (fun _ : Unit => F) allows K step () a) :
    F (step a) = !F a := by
  have e := h.2 0
  change F (step a) = value (.cross (normal (F a))) at e
  exact e.trans (by cases F a <;> rfl)

/-- The two starts may even have different records, step maps, and choices of
    which native member realizes the first step. Only this first crossing is used. -/
theorem excluded {F : Setting → Bool} (obs : OnDelivery F)
    {R S : Type*} {allows : R → Setting → Prop} {permits : S → Setting → Prop}
    {K : Finset R} {L : Finset S} {step next : Setting → Setting}
    (e : HeldOnD (fun _ : Unit => F) allows K step () east)
    (w : HeldOnD (fun _ : Unit => F) permits L next () west)
    (er : ∃ i, step east = move i east) (wr : ∃ j, next west = move j west) :
    F east = F west := by
  obtain ⟨i,hi⟩ := er
  obtain ⟨j,hj⟩ := wr
  have he := crosses e
  have hw := crosses w
  rw [hi] at he
  rw [hj] at hw
  have eq := he.symm.trans ((obs _ _ (nextMeet _ _ middle.1 middle.2 i j)).trans hw)
  simpa using congrArg Bool.not eq

/-- On the whole family, the member supplying the observed injective action may
    depend on the input. The other member must then have the same action. -/
theorem bothMembers {Y : Type*} (F : Setting → Y) (obs : OnDelivery F)
    (Un : Y → Y) (inj : Function.Injective Un)
    (one : ∀ a, ∃ i, F (move i a) = Un (F a)) :
    (∃ f : Fin 4 → Y, ∀ a, F a = f (lamp a)) ∧ ∀ a i, F (move i a) = Un (F a) := by
  have equal (a b : Setting) (same : lamp a = lamp b) : F a = F b := by
    by_cases eq : key a = key b
    · exact obs _ _ eq
    obtain ⟨i,hi⟩ := one a
    obtain ⟨j,hj⟩ := one b
    exact inj (hi.symm.trans ((obs _ _ (nextMeet a b same eq i j)).trans hj))
  have onto : ∀ j : Fin 4, ∃ a : Setting, lamp a = j := by decide
  choose rep good using onto
  refine ⟨⟨fun j => F (rep j),fun a => equal _ _ (good _).symm⟩,?_⟩
  have any : ∀ (a : Setting) (i j : Bool), lamp (move i a) = lamp (move j a) := by decide
  intro a i
  obtain ⟨j,hj⟩ := one a
  exact (equal _ _ (any a i j)).trans hj

end Astra.HeldCross316
