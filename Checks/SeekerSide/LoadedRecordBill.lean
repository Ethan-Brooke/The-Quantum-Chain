import OriginalFirstRecord

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFOne.TurnWriter APFOne.OccupiedFlight APFOne.RelativeRead

namespace APFOne.LoadedRecordBill

/-- On arbitrary phase-loaded fields, two actual successes of the original first writer
create the same new key and agree on every registered reading when the books and the two
listed marks agree initially. The fields and the hidden ring cells may differ. -/
theorem same_first_registered (p : V3) {x y a b : St gTwo}
    (books : x.1.1 = y.1.1) (marks : reported x = reported y)
    (absent : x.1.1 (pairKey p) = false)
    (left : step gTwo gTwo (writer p) x a) (right : step gTwo gTwo (writer p) y b) :
    y.1.1 (pairKey p) = false ∧ a.1.1 (pairKey p) = true ∧ b.1.1 (pairKey p) = true ∧
    a.1.1 = b.1.1 ∧ reported a = reported b ∧ (∀ d : Dist gTwo, d.val a = d.val b) := by
  obtain ⟨_,rfl⟩ := left
  obtain ⟨_,rfl⟩ := right
  have book : (act (writer p) x).1.1 = (act (writer p) y).1.1 := by
    change Function.update x.1.1 (TiedGrid.pairRec (0,0) p false) true =
      Function.update y.1.1 (TiedGrid.pairRec (0,0) p false) true
    rw [books]
  refine ⟨books ▸ absent, Function.update_self .., Function.update_self .., book, marks, ?_⟩
  rintro ⟨d,⟨r,rfl⟩ | ⟨i,rfl⟩⟩
  · cases r with
    | inl u => exact congrFun book (TiedGrid.wayRec u.1 (0,0) u.2.1 u.2.2)
    | inr u => exact congrFun book (TiedGrid.pairRec (0,0) u.1 u.2)
  · fin_cases i
    · exact congrArg Prod.fst marks
    · exact congrArg Prod.snd marks

def otherWriter (p : V3) : Fr gTwo gTwo := .grid _ (.mkPair (0,0) p true)
def otherAddress (p : V3) : Rec gTwo := Sum.inl (TiedGrid.pairRec (0,0) p true)

/-- The second outcome of a pair making has a different retained address. -/
theorem other_not_kept (p : V3) : otherAddress p ∉ resource gTwo (pKeepTwo p).val := by
  rw [ServingMotion.original_records]
  intro h
  rcases Finset.mem_union.mp h with first | second
  · obtain ⟨_,hk,e⟩ := Finset.mem_map.mp first
    obtain rfl := Finset.mem_singleton.mp hk
    cases e
  · obtain ⟨_,_,e⟩ := Finset.mem_map.mp second
    cases e

/-- Any prefix or suffix is allowed. One execution branch charging the opposite pair
record is already outside the original three-address set. -/
theorem other_writer_changes_resource (p : V3) {h : Ctx} (before : Word Fr gTwo gTwo)
    (after : Word Fr gTwo h) :
    resource gTwo ⟨h,before.append (.cons (otherWriter p) after)⟩ ≠ resource gTwo (pKeepTwo p).val := by
  intro eq
  apply other_not_kept p
  rw [← eq]
  change otherAddress p ∈ charge (before.append (.cons (otherWriter p) after))
  rw [charge_append]
  apply Finset.mem_union_right
  change otherAddress p ∈ keptFrag gTwo gTwo gTwo (otherWriter p) ∪ charge after
  apply Finset.mem_union_left
  exact Finset.mem_map.mpr ⟨_,Finset.mem_singleton_self _,rfl⟩

/-- On an initially absent opposed address the opposite maker alone cannot
satisfy the unchanged keeper's first read. -/
theorem other_then_keeper_fails (p : V3) (x y : St gTwo)
    (absent : x.1.1 (pairKey p) = false) :
    ¬ Executes step (Word.cons (otherWriter p) (pKeepTwo p).val.2) x y := by
  rintro ⟨_,⟨_,rfl⟩,tail⟩
  have key := ((ServingMotion.executes_iff p _ _).mp tail).1
  have ne : TiedGrid.pairRec (0,0) p false ≠ TiedGrid.pairRec (0,0) p true := by
    intro e
    cases e
  change Function.update x.1.1 (TiedGrid.pairRec (0,0) p true) true (pairKey p) = true at key
  rw [Function.update_of_ne ne,absent] at key
  exact Bool.noConfusion key

/-- Keeping the named keeper after the opposite write incurs four distinct addresses. -/
theorem other_then_keeper_costs_four (p : V3) :
    calibration gTwo (resource gTwo ⟨(pKeepTwo p).val.1,
      Word.cons (otherWriter p) (pKeepTwo p).val.2⟩) = 4 := by
  have union : resource gTwo ⟨(pKeepTwo p).val.1, Word.cons (otherWriter p) (pKeepTwo p).val.2⟩ =
      insert (otherAddress p) (resource gTwo (pKeepTwo p).val) := by
    change ({TiedGrid.pairRec (0,0) p true} : Finset _).map (inlE gTwo) ∪
        resource gTwo (pKeepTwo p).val = _
    simp [otherAddress,inlE]
  rw [union]
  have old := ServingMotion.exact_bill p
  unfold calibration at old ⊢
  rw [Finset.card_insert_of_notMem (other_not_kept p),Nat.cast_add,Nat.cast_one,old]
  norm_num

end APFOne.LoadedRecordBill

#print axioms APFOne.LoadedRecordBill.same_first_registered
#print axioms APFOne.LoadedRecordBill.other_not_kept
#print axioms APFOne.LoadedRecordBill.other_writer_changes_resource
#print axioms APFOne.LoadedRecordBill.other_then_keeper_fails
#print axioms APFOne.LoadedRecordBill.other_then_keeper_costs_four
