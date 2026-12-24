/-
name: APFSeeker_Two_lists_of_members_of_one_length_have_the_same_number_exactly_when_at_each_place_the_marks_of_the_one_are_a_reordering_of_the_marks_of_the_other
title: Two lists of members of one length have the same number exactly when at each place the marks of the one are a reordering of the marks of the other
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 376, what a completed family keeps of its members (Closet seeker/376), 23 December 2026, 16:12. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 countFormula, trueCount, columns, finiteCriterion: each place may have a reordering of its own.
note: P11 is not claimed derived and stays counted. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSeeker_TheMarksOfAListOfMembersAtOnePlace
import Theorems.Thm_APFSeeker_To_count_the_marks_of_two_members_at_each_place_one_at_least_and_both_keeps_of_the_two_just_their_total
import Definitions.Def_APFSeeker_TwoMembersBundledAsOneAtLeastAndBothAtEachPlace

set_option autoImplicit false

noncomputable section

namespace Seeker.Raw376

open Seeker.Raw375

open Seeker.Raw374

open APFB01 (physicalClass PhysicalState)

open Astra.OriginalMergeScope (blocks)

open Seeker.Bill367

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFSib.K1FromTheTable APFBuilder.K1Closed APFSib.K1OnNRings

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.HeldRingWorld

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFBuilder.OccupantRebuilt

open APFSib.K1Experiments APFSib.K2OnTheOccupant APFSib.K2Readout Matrix

open Seeker.Bill369

open Seeker.Bill370 APFSib.K2OneRun Astra.MergeReread Seeker.Link371 Seeker.Find372

open APFOne (gTwo cap)

open Seeker.Raw373

variable {n : ℕ} (δ : NNReal) (C : ℕ → NNReal) (hC : ∀ g, δ * (2 * g : ℕ) ≤ C g) (hd : 0 < δ)

theorem countFormula (L : List (Outs n)) (r : Fin n) (t : Bool) :
    let z := famNum L r
    (((column L (r,t)).count true : ℕ) : ℝ) =
      ((L.length:ℝ) - z.re + (if t then -z.im else z.im)) / 2 := by
  dsimp only
  induction L with
  | nil => simp [column,famNum]
  | cons a L ih =>
    have next : famNum (a :: L) r = ph (a (r,false)) (a (r,true)) + famNum L r := by
      simp [famNum,phases]
    rw [next, show column (a :: L) (r,t) = a (r,t) :: column L (r,t) from rfl,
      List.count_cons,List.length_cons,Complex.add_re,Complex.add_im]
    push_cast
    cases t <;> cases h : a (r,false) <;> cases k : a (r,true) <;>
      simp [ph] at ih ⊢ <;> linarith

theorem trueCount (L K : List Bool) (len : L.length = K.length) :
    L.Perm K ↔ L.count true = K.count true := by
  constructor
  · intro p
    exact p.count_eq _
  have total (M : List Bool) : M.count true + M.count false = M.length := by
    induction M with
    | nil => rfl
    | cons a M ih => cases a <;> simp <;> omega
  intro h
  apply List.perm_iff_count.mpr
  intro b
  have x := total L
  have y := total K
  cases b <;> omega

theorem columns (L K : List (Outs n)) (len : L.length = K.length) :
    famNum L = famNum K ↔ ∀ i, (column L i).Perm (column K i) := by
  have size (i : Rd n) : (column L i).length = (column K i).length := by
    simp [column,len]
  constructor
  · intro e i
    apply (trueCount _ _ (size i)).mpr
    obtain ⟨r,t⟩ := i
    have a := countFormula L r t
    rw [e,len] at a
    exact_mod_cast a.trans (countFormula K r t).symm
  · intro h
    funext r
    have atSide (t : Bool) := (trueCount _ _ (size (r,t))).mp (h (r,t))
    have g (t : Bool) := countFormula L r t
    have u := g true
    have v := g false
    rw [atSide,len,countFormula] at u v
    simp only [if_true, Bool.false_eq_true, if_false] at u v
    apply Complex.ext <;> linarith

/-- This criterion compares physical readings only when their family lengths
    agree. A length-changing merge needs its own normalization and resource law. -/
theorem finiteCriterion {A : Type*} (F : List (Outs n) → A) :
    (∀ L K, L.length = K.length → famNum L = famNum K → F L = F K) ↔
    (∀ L K, L.length = K.length → (∀ i, (column L i).Perm (column K i)) → F L = F K) := by
  constructor
  · exact fun h L K k e => h L K k ((columns L K k).mpr e)
  · exact fun h L K k e => h L K k ((columns L K k).mp e)

end Seeker.Raw376
