/-
name: APFVoid_A_finished_total_keeps_a_question_of_its_own_old_port_open_through_every_paid_word_so_no_later_word_makes_it_like_another_and_one_bill_for_all_five_needs_nine_records
title: A finished total keeps a question of its own old port open through every paid word, so no later word makes it like another, and one bill for all five needs nine records
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 035, one ring calibrates the two-ring sum (Closet void/one-ring-unit-096), 23 December 2026, 13:17; research, carried under record 196. Definitions are placed apart from theorems, and raised limits are taken out. No statement
 is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. independentSeats, sameAtEveryCapacity: equal totals, at every capacity.
 2. carries, oldTest, commonBill: what the paid history keeps.
note: P10 is not derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. The general input of oriented multiplicity is not derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_Five_fresh_questions_of_the_field_at_six_units_in_all_each_refuse_one_total_of_the_five_and_allow_the_other_four
import Definitions.Def_APFVoid_FiveQuestionsOfTheFieldByLapsAndPlace

set_option autoImplicit false

noncomputable section

namespace Astra.UnitHistory096

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open OccupiedFlight (charge charge_append)

open TicksBeforePair (site)

open EmissionMultiplicity (W source)

open UnitSeats096 (Seat index held bankBit)

open UnitInlet096 (selected readPort)

open UnitReturn096 (port twice)

theorem independentSeats (a b : Seat) :
    Seeker.Domain089.context89 (held a b).2 0 = (false,bankBit a) ∧
    Seeker.Domain089.context89 (held a b).2 1 = (false,bankBit b) := by
  fin_cases a <;> fin_cases b <;> constructor <;> apply Prod.ext
  all_goals first | rfl | (funext j; fin_cases j <;> rfl)

theorem sameAtEveryCapacity (a b c d : Seat) (same : index a b=index c d)
    (C : NNReal) {g : Ctx} (u : Word Fr gTwo g) :
    InClass C gTwo source ⟨_,(selected a b).append u⟩ ↔
    InClass C gTwo source ⟨_,(selected c d).append u⟩ := by
  rw [UnitInlet096.future,UnitInlet096.future,same]

private theorem updated (book : TiedGrid.Rc → Bool) (k e : TiedGrid.Rc) (old : book e=true) :
    Function.update book k true e = true := by
  by_cases h : e=k
  · subst e; simp
  · simpa [Function.update_of_ne h] using old

private theorem one {g h : Ctx} (f : Fr g h) (s : St g) (k : TiedGrid.Rc) (old : s.1.1 k=true) :
    (act f s).1.1 k=true := by
  cases f with
  | marks | knockBoth => exact old
  | grid _ op =>
    cases op with
    | mk | mkPair => exact updated _ _ _ old
    | rd | rdPair | tick1 | tick2 => exact old

theorem carries {g h : Ctx} (w : Word Fr g h) (s : St g) (t : St h)
    (go : Executes step w s t) (k : TiedGrid.Rc) (old : s.1.1 k=true) : t.1.1 k=true := by
  induction w with
  | nil => cases go; exact old
  | cons f rest ih => obtain ⟨m,⟨_,rfl⟩,tail⟩ := go; exact ih _ _ tail (one f _ k old)

private theorem readCovered (k : Fin 5) : charge (readPort k) ⊆ UnitReturn096.fees k := by
  unfold UnitReturn096.fees
  rw [show Seeker.Dispatch.keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  fin_cases k <;> decide +kernel

/-- Every paid continuation of an already delivered total still admits
a free reread of its original selected port. A fresh different total refuses it. -/
theorem oldTest (a b c d : Seat) (diff : index a b ≠ index c d) (w : W) (C : NNReal)
    (paid : InClass C gTwo source ⟨_,(selected a b).append w⟩) :
    InClass C gTwo source ⟨_,((selected a b).append w).append (readPort (index a b))⟩ ∧
    ¬ InClass C gTwo source ⟨_,(selected c d).append (readPort (index a b))⟩ := by
  let k := index a b
  let address := TiedGrid.wayRec false (0,0) (port k) true
  have drawn (j : Fin 5) : (twice j).1.1 (TiedGrid.wayRec false (0,0) (port j) true)=true := by
    fin_cases j <;> decide +kernel
  obtain ⟨⟨y,go⟩,bill⟩ := paid
  obtain ⟨m,pre,mid⟩ := (executes_append step _ _ _ _).mp go
  have out := ((UnitInlet096.exits a b k m).mp pre).2
  have old : y.1.1 address=true := carries w m y mid address (out ▸ drawn k)
  constructor
  · constructor
    · exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,go,_,⟨old,rfl⟩,rfl⟩⟩
    · change ((charge _).card:NNReal) ≤ _
      rw [charge_append,Finset.union_eq_left.mpr ?_]
      · exact bill
      · rw [charge_append,selected,UnitInlet096.price]
        exact (readCovered _).trans (Finset.subset_union_left)
  · intro yes
    exact diff ((UnitInlet096.reread _ _ _ _).mp yes).1.symm

/-- A common spent set for all five executed histories must cover all five
different port keys, the home key and the three original service keys. -/
theorem commonBill (S : Finset (Rec gTwo)) (covers : ∀ k,UnitReturn096.fees k ⊆ S) :
    9 ≤ S.card := by
  let allPorts := Finset.univ.biUnion UnitReturn096.fees
  have all : allPorts ⊆ S := Finset.biUnion_subset.mpr (fun k _ => covers k)
  have size : allPorts.card=9 := by
    unfold allPorts UnitReturn096.fees
    rw [show Seeker.Dispatch.keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    decide +kernel
  rw [←size]; exact Finset.card_le_card all

end Astra.UnitHistory096
