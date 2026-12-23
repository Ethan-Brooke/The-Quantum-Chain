/-
name: APFVoid_a_knock_of_some_rings_but_not_all_never_becomes_a_knock_of_the_whole_context_through_any_delivery_and_one_paid_draw_tells_them_apart
title: A knock of some rings but not all never becomes a knock of the whole context through any delivery, and one paid draw tells them apart
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, a knock carried through a delivery on held rings, Closet 7fda253ba, void/knock-through-delivery, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. globalRead, canGlobal: a knock of every ring, ring 0 with them, can be done and changes no reading against ring 0.
 2. countAfter, properAfter: a delivery keeps how many rings are chosen, so some but not all stays some but not all.
 3. noWholeTurn: with full capacity, one common draw tells the knock before the word from the whole knock after it.
 4. twoPlusTwo, oneRecord: with four rings placed two and two, one draw does so at eps.
note: Void: on that placement one member's turn is not the whole context's turn. Sib's row 4273 places two members otherwise, as m times n rings, and there one
 knock of either is the one knock of the context. P10 stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_AllRingsSomeButNotAllAndFourRingsPlacedTwoAndTwo
import Theorems.Thm_APFVoid_a_knock_before_a_delivery_is_the_same_knock_after_it_on_the_rings_where_it_has_come_and_both_ends_read_alike
import Definitions.Def_APFVoid_AKnockOfASetOfRingsWhereAWordCarriesItAndARoomWhoseDrawnReadingsAreMarked

set_option autoImplicit false

namespace Astra.DeliveredKnock

open APFPaper1.Continuation APFSib.MobiusOccupant.ContextHoldReach

open APFBuilder.K1OnHeldRings APFSib.HeldRingWorld APFBuilder.OccupantRebuilt

open Astra.HeldPairDeletion (relativeDistinction nextDraw mixed)

theorem globalRead {g : ℕ} (o : Outs (g+1)) :
    readAgainst ((knock (allRings _)).act o) = readAgainst o := by
  funext ⟨i,b⟩
  have eq (p q r s : Bool) : against (!q) p (!s) r = against p q r s := by
    revert p q r s; decide
  have turn0 (j : Fin (g+1)) : (knock (allRings _)).act o (j,false) = !o (j,true) := by
    simp [Hold.act,mono,knock,allRings]
  have turn1 (j : Fin (g+1)) : (knock (allRings _)).act o (j,true) = o (j,false) := by
    simp [Hold.act,mono,knock,allRings]
  simp only [readAgainst,turn0,turn1,eq]

theorem canGlobal (m : Made) {g : ℕ} (x : StM m g) :
    ∃ y, Executes (stepM m) (localStep (allRings _)) x y ∧
      readAgainst (m.outs g y.1) = readAgainst (m.outs g x.1) := by
  let z : StM m g := (m.act g (knock (allRings _)) x.1,x.2)
  have e : readAgainst (m.outs g z.1) = readAgainst (m.outs g x.1) := by
    change readAgainst (m.outs g (m.act g _ x.1)) = _
    rw [m.acts,globalRead]
  exact ⟨z,⟨z,⟨rfl,fun j _ => congrFun e j⟩,rfl⟩,e⟩

theorem countAfter {g h : ℕ} (w : Word Fr g h) (S : Fin (g+1) → Bool) :
    Fintype.card {j // carried w S j = true} = Fintype.card {i // S i = true} := by
  apply Fintype.card_congr
  exact ⟨fun q => ⟨origin w q.val,q.property⟩,
    fun p => ⟨(origin w).symm p.val,by simpa [carried] using p.property⟩,
    fun q => Subtype.ext ((origin w).symm_apply_apply q.val),
    fun p => Subtype.ext ((origin w).apply_symm_apply p.val)⟩

theorem properAfter {g h : ℕ} (w : Word Fr g h) (S : Fin (g+1) → Bool) (p : proper S) :
    proper (carried w S) := by
  obtain ⟨⟨i,l⟩,j,r⟩ := p
  exact ⟨⟨(origin w).symm i,by simpa [carried] using l⟩,
    (origin w).symm j,by simpa [carried] using r⟩

theorem localChanges {n : ℕ} (S : Fin n → Bool) (p : proper S) (o : Outs n) :
    mixed o ((knock S).act o) := by
  obtain ⟨⟨i,l⟩,j,r⟩ := p
  change (∃ i, bits o i = bits ((knock S).act o) i) ∧ ∃ j, bits o j ≠ bits ((knock S).act o) j
  constructor
  · exact ⟨i,by simp [bits,Hold.act,mono,knock,l]⟩
  · refine ⟨j,?_⟩
    have turn : bits ((knock S).act o) j = (!o (j,true),o (j,false)) := by
      simp [bits,Hold.act,mono,knock,r]
    rw [turn]
    unfold bits
    cases o (j,false) <;> cases o (j,true) <;> decide

/-- A single existing relative draw distinguishes a true local pre-knock from
    a whole-context post-knock through *any* common, successful delivery. -/
theorem noWholeTurn (m : Made) {g h : ℕ} (w : Word Fr g h) (S : Fin (g+1) → Bool)
    (pr : proper S) {x y : StM m g} {a b : StM m h}
    (early : Executes (stepM m) (localStep S) x y)
    (base : Executes (stepM m) w x a) (acted : Executes (stepM m) w y b)
    (eps : NNReal) (C : ℕ → NNReal) (budget : eps * (2*g : ℕ) ≤ C g) :
    ∃ i : Rd h, ¬ (CtM m eps C g x ⟨h,((localStep S).append w).append (.single (.draw i))⟩ ↔
      CtM m eps C g x ⟨h,(w.append (localStep (allRings _))).append (.single (.draw i))⟩) := by
  obtain ⟨z,global,read⟩ := canGlobal m a
  have earlyGo := (executes_append (stepM m) _ _ _ _).mpr ⟨y,early,acted⟩
  have lateGo := (executes_append (stepM m) _ _ _ _).mpr ⟨a,base,global⟩
  obtain ⟨mid,one,last⟩ := early
  obtain ⟨rfl,_⟩ := one
  cases last
  have q := (throughWord m w S base acted (m.acts _ _ _) rfl).1
  have mix := localChanges _ (properAfter w S pr) (m.outs _ a.1)
  rw [← q] at mix
  obtain ⟨i,ne⟩ := relativeDistinction mix
  refine ⟨i,?_⟩
  rw [nextDraw m _ earlyGo eps C budget i,nextDraw m _ lateGo eps C budget i,read]
  cases ha : readAgainst (m.outs h a.1) i <;> cases hb : readAgainst (m.outs h b.1) i <;> simp_all

theorem twoPlusTwo : proper leftTwo := ⟨⟨3,rfl⟩,0,rfl⟩

/-- On the blank four-ring room a single relative draw already suffices.
    Its exact successful charge is epsilon. -/
theorem oneRecord (m : Made) (eps : NNReal) (C : ℕ → NNReal) (cap : eps ≤ C 3) :
    let i : Rd 3 := (1,true)
    let probe : Word Fr 3 3 := .single (.draw i)
    ∃ x : StM m 3, x.2=∅ ∧
      CtM m eps C 3 x ⟨3,(localStep leftTwo).append probe⟩ ∧
      (¬ CtM m eps C 3 x ⟨3,(localStep (allRings 4)).append probe⟩) ∧
      calibration eps 3 (resource 3 ⟨3,(localStep leftTwo).append probe⟩) = eps := by
  intro i probe
  obtain ⟨z,bare⟩ := m.every 3 (fun _ => false)
  let x : StM m 3 := (z,∅)
  let after (S : Fin 4 → Bool) : StM m 3 := (m.act 3 (knock S) z,∅)
  have one (S : Fin 4 → Bool) : Executes (stepM m) (localStep S) x (after S) :=
    ⟨_,⟨rfl,by simp [x]⟩,rfl⟩
  have cell (S : Fin 4 → Bool) : readAgainst (m.outs 3 (after S).1) i =
      readAgainst ((knock S).act (fun _ => false)) i := by
    change readAgainst (m.outs 3 (m.act _ _ z)) i = _
    rw [m.acts,bare]
  have yes : readAgainst (m.outs 3 (after leftTwo).1) i = true := (cell _).trans (by decide)
  have no : readAgainst (m.outs 3 (after (allRings 4)).1) i = false := (cell _).trans (by decide)
  have cost : calibration eps 3 (resource 3 ⟨3,(localStep leftTwo).append probe⟩) = eps := by
    simp [localStep,probe,Word.single,Word.append,calibration,resource,keptByFragments,keptFrag]
  refine ⟨x,rfl,⟨⟨_,(executes_append _ _ _ _ _).mpr ⟨_,one _,_,⟨rfl,yes⟩,rfl⟩⟩,cost.le.trans cap⟩,?_,cost⟩
  rintro ⟨⟨v,go⟩,_⟩
  obtain ⟨mid,h,_,⟨_,hit⟩,_⟩ := (executes_append _ _ _ _ _).mp go
  obtain ⟨z',⟨rfl,_⟩,tail⟩ := h
  cases tail
  exact Bool.false_ne_true (no.symm.trans hit)

end Astra.DeliveredKnock
