import RelativeRead

set_option autoImplicit false
set_option maxRecDepth 8000
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm APFOne.TurnWriter

namespace APFOne.RelativeRead

private def polarity (b : Bool) (e : Expr) : Expr := if b then e else .cross e

/-- Copy the two requested sign tests into the existing own cells.
All inside cells, including the two drives, use their original variables. -/
def testingWire (want : Outputs) : Wire twoModulators.dims :=
  (fun i => if i.val = 0 then polarity want.1 hiExpr else polarity want.2 loExpr,
   fun j => .var (2+j.val))

private abbrev writer (want : Outputs) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators (testingWire want))
private abbrev checkOwn (i : Fin 2) : Fr gTwo gTwo := .marks (0,0) (.read twoModulators i)
def tested (want : Outputs) (s : St gTwo) := act (writer want) s
def probe (want : Outputs) : Word Fr gTwo gTwo :=
  .cons (writer want) (.cons (checkOwn 0) (.single (checkOwn 1)))
def queryServe (p : V3) (want : Outputs) := (probe want).append (pKeepTwo p).val.2

private theorem hi_ok (want : Outputs) (s : St gTwo) :
    runs (checkOwn 0) (tested want s) ↔ (code s).1 = want.1 := by
  have bit := congrArg Prod.fst (reads_relative s)
  change (value ((report s).2.1 0) || (!true)) = (code s).1 at bit
  simp only [Bool.not_true,Bool.or_false] at bit
  rw [← bit]
  rcases want with ⟨a,b⟩
  cases a
  · change (!(value ((report s).2.1 0))) = true ↔ value ((report s).2.1 0) = false
    cases value ((report s).2.1 0) <;> decide
  · rfl

private theorem lo_ok (want : Outputs) (s : St gTwo) :
    runs (checkOwn 1) (tested want s) ↔ (code s).2 = want.2 := by
  have bit := congrArg Prod.snd (reads_relative s)
  change (value ((report s).2.1 1) || (!true)) = (code s).2 at bit
  simp only [Bool.not_true,Bool.or_false] at bit
  rw [← bit]
  rcases want with ⟨a,b⟩
  cases b
  · change (!(value ((report s).2.1 1))) = true ↔ value ((report s).2.1 1) = false
    cases value ((report s).2.1 1) <;> decide
  · rfl

theorem probe_executes (want : Outputs) (s y : St gTwo) :
    Executes step (probe want) s y ↔ code s = want ∧ y = tested want s := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩
    exact ⟨Prod.ext ((hi_ok want s).mp a) ((lo_ok want s).mp b),rfl⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,⟨trivial,rfl⟩,_,⟨(hi_ok want s).mpr (congrArg Prod.fst ok),rfl⟩,
      _,⟨(lo_ok want s).mpr (congrArg Prod.snd ok),rfl⟩,rfl⟩

theorem tested_inside (want : Outputs) (s : St gTwo) :
    ∀ j, value ((tested want s).2.2 j) = value (s.2.2 j) := by
  intro j; fin_cases j <;> rfl

/-- Full service recovers the exact B01 endpoint of uninstrumented service on the
same start, even for arbitrary initial own bits and drives. -/
theorem same_served_class (C : NNReal) (want : Outputs) (s : St gTwo) :
    APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish (tested want s)) =
      APFB01.physicalClass (InClass C gTwo) (ServingMotion.finish s) := by
  apply Quot.sound
  apply ReturnTest.agree_gives_same_profile
  refine ⟨rfl,?_,?_⟩
  · intro i; fin_cases i <;> rfl
  · intro j; fin_cases j <;> rfl

theorem query_bill (p : V3) (want : Outputs) :
    resource gTwo ⟨gTwo,queryServe p want⟩ = resource gTwo (pKeepTwo p).val := by
  let B := resource gTwo (pKeepTwo p).val
  have empty (i : Fin 2) : keptFrag gTwo gTwo gTwo (checkOwn i) = ∅ := Finset.map_empty _
  have covered : keptFrag gTwo gTwo gTwo (writer want) ⊆ B := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    dsimp [B]
    rw [ServingMotion.original_records]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  change keptFrag gTwo _ _ (writer want) ∪ (keptFrag gTwo _ _ (checkOwn 0) ∪ (keptFrag gTwo _ _ (checkOwn 1) ∪ B)) = B
  rw [empty,empty,Finset.empty_union,Finset.empty_union,Finset.union_eq_right.mpr covered]

theorem query_serves (C : NNReal) (hc : 1 ≤ C) (p : V3) (want : Outputs) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) :
    (InClass C gTwo s ⟨gTwo,queryServe p want⟩ ↔ code s = want) ∧
    (code s = want → Executes step (queryServe p want) s (ServingMotion.finish (tested want s))) ∧
    calibration gTwo (resource gTwo ⟨gTwo,queryServe p want⟩) = 3 := by
  have bill := query_bill p want
  have service := (ServingMotion.executes_iff p (tested want s) _).mpr ⟨paid,rfl⟩
  have pass (ok : code s = want) : Executes step (queryServe p want) s (ServingMotion.finish (tested want s)) :=
    (executes_append step _ _ _ _).mpr ⟨_,(probe_executes ..).mpr ⟨ok,rfl⟩,service⟩
  refine ⟨⟨?_,?_⟩,pass,(congrArg (calibration gTwo) bill).trans (ServingMotion.exact_bill p)⟩
  · rintro ⟨⟨_,run⟩,_⟩
    obtain ⟨_,start,_⟩ := (executes_append step _ _ _ _).mp run
    exact ((probe_executes ..).mp start).1
  · intro ok
    exact ⟨⟨_,pass ok⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩

private theorem first_four (a : Outputs) (i j : Fin 4) :
    quarter^[i.val] a = quarter^[j.val] a ↔ i = j := by decide +revert

theorem four_distinct (s : St gTwo) (m n : Nat) (i j : Fin 4)
    (ha : APFPaper5.K1.SideAndRing.held (readsCell (firstOf s.2)))
    (hb : APFPaper5.K1.SideAndRing.held (readsCell (secondOf s.2))) :
    code (moved s m (n+i.val)) = code (moved s m (n+j.val)) ↔ i = j := by
  rw [relative_four _ _ _ _ ha hb,relative_four _ _ _ _ ha hb]
  exact first_four _ i j

#print axioms probe_executes
#print axioms tested_inside
#print axioms same_served_class
#print axioms query_bill
#print axioms query_serves
#print axioms four_distinct
end APFOne.RelativeRead
