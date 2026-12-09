import RelativeProbe

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm APFOne.TurnWriter

namespace APFOne.RelativeRead

def knockWord : Nat → Word Fr gTwo gTwo → Word Fr gTwo gTwo
  | 0, tail => tail
  | n+1, tail => .cons RelativeRecombination.secondKnock (knockWord n tail)

theorem split_knocks (n : Nat) (tail : Word Fr gTwo gTwo) (s y : St gTwo) :
    Executes step (knockWord n tail) s y ↔ Executes step tail (moved s 0 n) y := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,⟨_,result⟩,rfl⟩ := RelativeRecombination.original_second_knock_executes s
    change RelativeRecombination.shifted s = act RelativeRecombination.secondKnock s at result
    have sm : moved (RelativeRecombination.shifted s) 0 n = moved s 0 (n+1) := by
      change (_,knockSecond^[n] (knockSecond s.2)) = (_,knockSecond^[n+1] s.2)
      rw [Function.iterate_succ_apply]
      rfl
    constructor
    · rintro ⟨_,⟨_,rfl⟩,run⟩
      rw [← sm, result]
      exact (ih _).mp run
    · intro run
      refine ⟨_,⟨trivial,result⟩,(ih _).mpr ?_⟩
      rwa [sm]

theorem knocks_bill (p : V3) (n : Nat) (want : Outputs) :
    resource gTwo ⟨gTwo,knockWord n (queryServe p want)⟩ = resource gTwo (pKeepTwo p).val := by
  induction n with
  | zero => exact query_bill p want
  | succ n ih =>
    change keptFrag gTwo _ _ RelativeRecombination.secondKnock ∪ resource gTwo ⟨gTwo,knockWord n (queryServe p want)⟩ = _
    rw [ih,Finset.union_eq_right]
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    rw [ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

/-- From any one paid jointly settled start, the test for the j-th relative
answer admits exactly the i=j original knock history. Matching words end with
the original full service and recover its uninstrumented B01 endpoint. -/
theorem served_four (C : NNReal) (hc : 1 ≤ C) (p : V3) (x : St gTwo) (i j : Fin 4)
    (paid : x.1.1 (pairKey p) = true)
    (ha : APFPaper5.K1.SideAndRing.held (readsCell (firstOf x.2)))
    (hb : APFPaper5.K1.SideAndRing.held (readsCell (secondOf x.2))) :
    let target := quarter^[j.val] (code x)
    let w := knockWord i.val (queryServe p target)
    (InClass C gTwo x ⟨gTwo,w⟩ ↔ i = j) ∧
    resource gTwo ⟨gTwo,w⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,w⟩) = 3 ∧
    (i = j → ∃ y, Executes step w x y ∧ APFB01.physicalClass (InClass C gTwo) y =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (moved x 0 i.val))) := by
  let target := quarter^[j.val] (code x)
  let s := moved x 0 i.val
  have base : moved x 0 0 = x := rfl
  have cycle (d : Nat) : code (moved x 0 d) = quarter^[d] (code x) := by
    simpa only [Nat.zero_add,base] using relative_four x 0 0 d ha hb
  have unique : code s = target ↔ i = j := by
    change code (moved x 0 i.val) = quarter^[j.val] (code x) ↔ _
    rw [← cycle j.val]
    simpa only [Nat.zero_add] using four_distinct x 0 0 i j ha hb
  obtain ⟨adm,run,_⟩ := query_serves C hc p target s paid
  have fixedBill := knocks_bill p i.val target
  have limit := fixedBill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2
  have pass (matchIJ : i = j) := (split_knocks i.val (queryServe p target) x _).mpr (run (unique.mpr matchIJ))
  refine ⟨⟨?_,fun eq => ⟨⟨_,pass eq⟩,limit⟩⟩,fixedBill,(congrArg (calibration gTwo) fixedBill).trans (ServingMotion.exact_bill p),
    fun eq => ⟨_,pass eq,same_served_class C target s⟩⟩
  rintro ⟨⟨y,exec⟩,_⟩
  have e := (split_knocks i.val (queryServe p target) x y).mp exec
  exact unique.mp (adm.mp ⟨⟨_,e⟩,(query_bill p target) ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩)

#print axioms split_knocks
#print axioms knocks_bill
#print axioms served_four
end APFOne.RelativeRead
