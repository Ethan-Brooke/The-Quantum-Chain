/-
name: APFVoid_in_Sibs_one_run_an_opposite_pair_adds_nothing_to_the_measured_bill_and_like_members_add_and_a_paid_reread_tells_the_two_orders_of_a_pair_apart
title: In Sib's one run an opposite pair adds nothing to the measured bill and like members add, and a paid reread tells the two orders of a pair apart
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, the Paper 5 merge and paid rereads, Closet void/paper5-merge-rereads, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 The measured value is the bill of the executed word less half of the bill of the whole list, with the preparation in the word.
 1. rawPair, rawLikes, rawCopies: how many marks an opposite pair, two like members, or k like members add.
 2. completed, wholeBill, measuredValue: the word runs from the seat, and its bill is one unit for each mark.
 3. measuredPair, measuredCopies, scores: an opposite pair changes the measured value by nothing, and k like members add k times one. No reading of families is assumed.
 4. reread, twoPaid: after the word, an address that was drawn can be asked again at the same whole price, and it is answered as it stands. For a pair in either order the bill is two units, and one such question tells the
    orders apart.
note: This is K1 on one occupant's own members, each held on rings of its own with a common reference. It is not said of what two occupants hold. The general input of oriented multiplicity is not derived. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TheMergedRunOfManyMembersItsMeasuredBillAndAPairInEitherOrder
import Theorems.Thm_APFVoid_in_Sibs_one_run_each_members_whole_end_is_recovered_from_its_place_in_the_finished_output_and_the_order_of_the_members_changes_one_paid_answer
import Definitions.Def_APFVoid_TheEndOfEachMemberReadByItsPlaceInTheFinishedOutput

set_option autoImplicit false

namespace Astra.MergeReread

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.K1OnNRings APFSib.HeldRingWorld

open APFBuilder.OccupantRebuilt APFSib.K2OneRun APFSib.K1Experiments

open APFSib.K2Readout

variable {n : ℕ}

private theorem holdOpp (h : Hold n) (p : Outs n) :
    h.act (opposite p) = opposite (h.act p) := by
  funext ⟨i,b⟩
  cases b <;> cases e : h.b i <;> cases f : h.c i <;>
    simp [opposite,Hold.act,mono,e,f]

theorem runOpp (l : List (Hold n)) (p : Outs n) :
    doneTo l (opposite p) = opposite (doneTo l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons h l ih =>
    change doneTo l (h.act (opposite p)) = opposite (doneTo l (h.act p))
    rw [holdOpp,ih]

theorem complementaryMarks (z : Outs n) :
    (marked z).card + (marked (opposite z)).card = 2*n := by
  have cmp : marked (opposite z) = (marked z)ᶜ := by
    ext i
    simp [marked,opposite]
  rw [cmp,Finset.card_compl]
  have bound := Finset.card_le_univ (marked z)
  simp [Rd] at bound ⊢
  omega

theorem rawPair (l : List (Hold n)) (p : Outs n) (L : Members n) :
    (marked (finish ((l,p) :: (l,opposite p) :: L))).card =
      (marked (finish L)).card + 2*n := by
  rw [marked_finish,marked_finish]
  simp only [List.map_cons,List.sum_cons,runOpp]
  have h := complementaryMarks (doneTo l p)
  omega

theorem rawLikes (l : List (Hold n)) (p : Outs n) (L : Members n) :
    (marked (finish ((l,p) :: (l,p) :: L))).card =
      (marked (finish L)).card + 2*(marked (doneTo l p)).card := by
  rw [marked_finish,marked_finish]
  simp only [List.map_cons,List.sum_cons]
  omega

theorem rawCopies (k : ℕ) (l : List (Hold n)) (p : Outs n) (L : Members n) :
    (marked (finish (List.replicate k (l,p) ++ L))).card =
      (marked (finish L)).card + k * (marked (doneTo l p)).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append]
    have first (K : Members n) : (marked (finish ((l,p) :: K))).card =
        (marked (doneTo l p)).card + (marked (finish K)).card := by
      rw [marked_finish,marked_finish]; rfl
    rw [first,ih,Nat.succ_mul]
    omega

theorem scores (e : ℝ) (l : List (Hold n)) (p : Outs n) (L : Members n) :
    familyReading e (ends ((l,p) :: (l,opposite p) :: L)) = familyReading e (ends L) ∧
    familyReading e (ends ((l,p) :: (l,p) :: L)) =
      familyReading e (ends L) + 2 * familyReading e [doneTo l p] := by
  have marks (K : Members n) : ((ends K).map fun z => (marked z).card).sum =
      (marked (finish K)).card := by rw [marked_finish]; simp [ends,List.map_map,Function.comp_def]
  simp only [family_by_marks]
  simp only [marks]
  simp only [ends,List.length_map,List.length_cons,List.map_cons,
    List.length_nil,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [rawPair l p L,rawLikes l p L]
  push_cast
  constructor <;> ring

theorem uniqueEnd {m : Made} {g k : ℕ} (w : Word Fr g k) {x : StM m g} {a b : StM m k}
    (u : Executes (stepM m) w x a) (v : Executes (stepM m) w x b) : a=b := by
  induction w with
  | nil => exact u.symm.trans v
  | cons f w ih =>
    obtain ⟨_,s,tail⟩ := u
    obtain ⟨_,t,rest⟩ := v
    cases f <;> obtain ⟨rfl,_⟩ := s <;> obtain ⟨rfl,_⟩ := t <;> exact ih tail rest

theorem drawAtEnd {g k : ℕ} (w : Word Fr g k) (i : Rd k) :
    drawn (w.append (.single (.draw i))) =
      insert (⟨i.1.val,by
        have e : g=k := by induction w with
                            | nil => rfl
                            | cons f w ih => cases f <;> exact ih i
        simpa only [e] using i.1.isLt⟩,i.2) (drawn w) := by
  induction w with
  | nil => rfl
  | cons f w ih =>
    cases f with
    | hold => exact ih i
    | draw j => change insert j _ = _; rw [ih,Finset.insert_comm]; rfl

theorem completed (m : Made) (L : Members n) :
    ∃ y : StM m (width L), Executes (stepM m) (merged L) (seatM m (width L)) y ∧
      readAgainst (m.outs (width L) y.1) = finish L ∧ y.2 = marked (finish L) := by
  let g := width L
  obtain ⟨u,b0,ru,pre⟩ := holds_run m [fromSeat (start L)] (seatM m g) rfl
  have ru' : readAgainst (m.outs g u.1) = start L := by
    rw [ru,show readAgainst (m.outs g (seatM m g).1) = fun _ => true from funext (seatM_reads m g)]
    exact every_reading_is_reached_from_the_seat _
  obtain ⟨v,b1,rv,mid⟩ := holds_run m (allRuns L) u b0
  rw [ru',the_members_run_side_by_side] at rv
  let D := marked (finish L)
  obtain ⟨y,go,vo,book⟩ := drawings_run m D.toList v (fun i hi => by
    rw [rv]; exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2)
  exact ⟨y,pre _ _ (mid _ _ go),by rw [vo,rv],by rw [book,b1,Finset.toList_toFinset,Finset.union_empty]⟩

theorem wholeBill (e : NNReal) (L : Members n) :
    calibration e (width L) (resource (width L) ⟨_,merged L⟩) = e * (marked (finish L)).card := by
  rw [bill,merged,after_draws,testWord_draws]

theorem measuredValue (e : NNReal) (L : Members n) :
    measured e L = (e : ℝ) * (marked (finish L)).card - (e : ℝ) * (L.length * n) := by
  rw [measured,wholeBill,the_whole_reading_costs_two_epsilon_a_ring]
  have size : 2 * width L = 2 * (L.length * n) := congrArg (2 * ·) (rings_eq L.length)
  rw [size]
  push_cast
  ring

theorem measuredPair (e : NNReal) (l : List (Hold n)) (p : Outs n) (L : Members n) :
    measured e ((l,p) :: (l,opposite p) :: L) = measured e L := by
  rw [measuredValue,measuredValue,rawPair l p L]
  simp only [List.length_cons]
  push_cast
  ring

theorem measuredCopies (e : NNReal) (k : ℕ) (l : List (Hold n)) (p : Outs n) (L : Members n) :
    measured e (List.replicate k (l,p) ++ L) =
      measured e L + k * ((e : ℝ) * (marked (doneTo l p)).card - (e : ℝ) * n) := by
  rw [measuredValue,measuredValue,rawCopies]
  simp only [List.length_append,List.length_replicate]
  push_cast
  ring

/-- After the actual word with its bill included, every true address can be reread
at the same whole price, and every false address refuses the same question. -/
theorem reread (m : Made) (e : NNReal) (C : ℕ → NNReal) (L : Members n)
    (fits : e * (marked (finish L)).card ≤ C (width L)) (i : Rd (width L)) :
    CtM m e C (width L) (seatM m (width L))
      ⟨_,(merged L).append (.single (.draw i))⟩ ↔ finish L i = true := by
  obtain ⟨y,go,reading,_⟩ := completed m L
  constructor
  · rintro ⟨⟨z,exec⟩,_⟩
    obtain ⟨v,initial,_,⟨_,hit⟩,_⟩ := (executes_append _ _ _ _ _).mp exec
    rw [uniqueEnd _ initial go] at hit
    change readAgainst (m.outs _ y.1) i = true at hit
    rwa [reading] at hit
  · intro hit
    have mem : i ∈ marked (finish L) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩
    refine ⟨⟨_,(executes_append _ _ _ _ _).mpr ⟨y,go,_,⟨rfl,?_⟩,rfl⟩⟩,?_⟩
    · rwa [reading]
    · rw [bill,drawAtEnd,merged,after_draws,testWord_draws]
      simpa [Finset.insert_eq_of_mem mem] using fits

theorem twoPaid (m : Made) (e : NNReal) (C : ℕ → NNReal) (fits : e*2 ≤ C 2) (b : Bool) :
    calibration e 2 (resource 2 ⟨_,merged (pair b)⟩) = e*2 ∧
    (CtM m e C 2 (seatM m 2) ⟨_,(merged (pair b)).append (.single (.draw ((0 : Fin 2),false)))⟩ ↔ b=true) := by
  have count : (marked (finish (pair b))).card = 2 := by cases b <;> decide
  have cost : e * (marked (finish (pair b))).card ≤ C (width (pair b)) := by
    change e * _ ≤ C 2
    rwa [count]
  exact ⟨(wholeBill e (pair b)).trans (by rw [count]; rfl),
    (reread m e C (pair b) cost ((0 : Fin 2),false)).trans (by cases b <;> decide)⟩

end Astra.MergeReread
