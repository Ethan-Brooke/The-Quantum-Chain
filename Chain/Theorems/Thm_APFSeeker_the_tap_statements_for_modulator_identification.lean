/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 150
name: APFSeeker_the_tap_statements_for_modulator_identification
title: Tap in the modulator identification
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 150, Tap150.lean and its original source and build records.
statement: Both copies of the same wire keep only original mark keys, and the read adds none.
-/
import Definitions.Def_APFSeeker_TheTapForModulatorIdentification

set_option autoImplicit false

namespace Seeker.Tap150

open APFPaper1.Continuation APFOne APFMark.Inside LawsOfForm

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

private theorem source (m : Memory) (k : Fin 18) :
    drawCell twoModulators.dims m (.var (2 + k.val)) = m.2 k := by
  change (if h : 2 + k.val < 2 then m.1 ⟨2 + k.val,h⟩
    else if h : 2 + k.val - 2 < 18 then m.2 ⟨2 + k.val - 2,h⟩ else Form.blank) = _
  have lo : ¬ 2 + k.val < 2 := by omega
  have hi : 2 + k.val - 2 < 18 := by omega
  simp only [dif_neg lo, dif_pos hi]
  apply congrArg m.2
  apply Fin.ext
  simp

theorem swapAction (j : Fin 18) (s : Room) : act (switchCell j) s = swapped j s := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    fin_cases i
    · exact source s.2 j
    · rfl
  · funext k
    change drawCell _ s.2 (if k.val = j.val then .var 0 else .var (2 + k.val)) =
        if k.val = j.val then s.2.1 0 else s.2.2 k
    split
    · rfl
    · exact source s.2 k

theorem undo (j : Fin 18) (s : Room) : swapped j (swapped j s) = s := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    by_cases e : i=0 <;> simp [swapped,e]
  · funext k
    by_cases e : k.val = j.val
    · have e' : k=j := Fin.ext e
      subst j
      simp [swapped]
    · simp [swapped,e]

/-- The positive test returns every field and raw form at the same reached cut. -/
theorem runIff (j : Fin 18) (s t : Room) :
    Executes step (test j) s t ↔ value (s.2.2 j) = true ∧ t = s := by
  have first : act (switchCell j) s = swapped j s := swapAction j s
  have second : act (switchCell j) (swapped j s) = s := (swapAction j _).trans (undo j s)
  have lit : runs readZero (swapped j s) ↔ value (s.2.2 j) = true := by
    change value (if (0 : Fin 2) = 0 then s.2.2 j else s.2.1 0) = true ↔ _
    simp
  constructor
  · rintro ⟨m,⟨_,hm⟩,n,⟨read,hn⟩,v,⟨_,hv⟩,ht⟩
    rw [first] at hm
    subst m
    change n = swapped j s at hn
    subst n
    rw [second] at hv
    change v = t at ht
    exact ⟨lit.mp read,ht.symm.trans hv⟩
  · rintro ⟨read,ht⟩
    subst t
    exact ⟨swapped j s,⟨trivial,first.symm⟩,swapped j s,⟨lit.mpr read,rfl⟩,
      s,⟨trivial,second.symm⟩,rfl⟩

/-- Both copies of the same wire keep only original mark keys, and the read adds none. -/
theorem cost (j : Fin 18) : charge (test j) ⊆ keys := by
  have hk := Dispatch.wireCost (swapWire j)
  change keptFrag gTwo gTwo gTwo (switchCell j) ∪
    (keptFrag gTwo gTwo gTwo readZero ∪ (keptFrag gTwo gTwo gTwo (switchCell j) ∪ ∅)) ⊆ keys
  have readCost : keptFrag gTwo gTwo gTwo readZero = ∅ := Finset.map_empty _
  simpa only [readCost,Finset.empty_union,Finset.union_empty,Finset.union_self] using
    (show keptFrag gTwo gTwo gTwo (switchCell j) ⊆ keys from hk)

theorem postAction (e : Expr) (s : Room) :
    act (post e) s = withZero (drawCell twoModulators.dims s.2 e) s := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    fin_cases i <;> rfl
  · funext k
    exact source s.2 k

theorem calibratedIff (j : Fin 18) (b : Bool) (scratch : Form) (s t : Room)
    (hs : s.2.1 0 = scratch) :
    Executes step (calibrated j b scratch) s t ↔ value (s.2.2 j) = b ∧ t = s := by
  let u := withZero (drawCell twoModulators.dims s.2 (signedTerm j b)) s
  have postEq : act (post (signedTerm j b)) s = u := postAction _ _
  have guard : runs readZero u ↔ value (s.2.2 j) = b := by
    change value (drawCell twoModulators.dims s.2 (signedTerm j b)) = true ↔ _
    cases b
    · change (!(value (drawCell twoModulators.dims s.2 (.var (2 + j.val))))) = true ↔ _
      rw [source]
      cases value (s.2.2 j) <;> decide
    · exact (congrArg value (source s.2 j)) ▸ Iff.rfl
  have restore : act (post (embed scratch)) u = s := by
    rw [postAction, an_arrangement_written_as_an_expression_is_drawn_as_itself]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext i
    fin_cases i
    · exact hs.symm
    · rfl
  constructor
  · rintro ⟨m,⟨_,hm⟩,n,⟨hr,hn⟩,v,⟨_,hv⟩,ht⟩
    rw [postEq] at hm
    subst m
    change n = u at hn
    subst n
    rw [restore] at hv
    change v = t at ht
    exact ⟨guard.mp hr,ht.symm.trans hv⟩
  · rintro ⟨hr,ht⟩
    subst t
    exact ⟨u,⟨trivial,postEq.symm⟩,u,⟨guard.mpr hr,rfl⟩,s,⟨trivial,restore.symm⟩,rfl⟩

theorem calibratedCost (j : Fin 18) (b : Bool) (scratch : Form) :
    charge (calibrated j b scratch) ⊆ keys := by
  have h1 := Dispatch.wireCost (postWire (signedTerm j b))
  have h2 := Dispatch.wireCost (postWire (embed scratch))
  change keptFrag gTwo gTwo gTwo (post (signedTerm j b)) ∪
    (keptFrag gTwo gTwo gTwo readZero ∪ (keptFrag gTwo gTwo gTwo (post (embed scratch)) ∪ ∅)) ⊆ keys
  have h0 : keptFrag gTwo gTwo gTwo readZero = ∅ := Finset.map_empty _
  rw [h0, Finset.empty_union, Finset.union_empty, Finset.union_subset_iff]
  exact ⟨h1,h2⟩

end Seeker.Tap150
