import OccupiedRhythm

set_option autoImplicit false
set_option maxRecDepth 8000

open APFPaper1.Continuation APFPaper6.TurnRule3 LawsOfForm APFMark.Inside
open APFOne.TurnWriter APFOne.KnockProfile APFOne.OccupiedRhythm

namespace APFOne.PhaseResponse
abbrev Ring := APFPaper5.K1.SideAndRing.St
private abbrev R := APFPaper5.K1.SideAndRing.knock
private abbrev Held := APFPaper5.K1.SideAndRing.held

/-- The first ring takes priority if its gate 2 differs from gate 3. -/
def reply (l r : Ring) : Bool := if l.2 2 == l.2 3 then r.2 3 else l.2 3

private theorem marker (z : Ring) :
    let y := R (R z)
    let v := R (R y)
    ((y.2 2 == y.2 3) = (v.2 2 == v.2 3)) ∧
    (y.2 2 ≠ y.2 3 ↔ Held y) ∧ (y.2 3 ≠ v.2 3 ↔ Held y) := by
  open RingBasin in
    let t := RingBasin.step (RingBasin.step (encode z))
    have eq : decode t = R (R z) :=
      (decode_step _).trans ((congrArg R (decode_step _)).trans (congrArg (fun s => R (R s)) (decode_encode z)))
    have ret : decode (RingBasin.step (RingBasin.step t)) = R (R (decode t)) :=
      (decode_step _).trans (congrArg R (decode_step _))
    have table : ∀ (a : Bool) (k : Fin 256),
        let u : Packed := (a,BitVec.ofNat 8 k.val)
        let f := (RingBasin.step (RingBasin.step u)).2
        (settledCode u || shortCode u) = true →
        ((u.2.getLsbD 2 == u.2.getLsbD 3) = (f.getLsbD 2 == f.getLsbD 3)) ∧
        (u.2.getLsbD 2 ≠ u.2.getLsbD 3 ↔ settledCode u = true) ∧
        (u.2.getLsbD 3 ≠ f.getLsbD 3 ↔ settledCode u = true) := by decide +kernel
    have h := terminal_cases (encode z)
    change (settledCode t || shortCode t) = true at h
    have q := table t.1 ⟨t.2.toNat,t.2.isLt⟩ (by simpa using h)
    dsimp only
    rw [← eq,← ret]
    unfold Held
    rw [← count_test_iff_held]
    simpa [decode,bits] using q

private theorem half_cycle_reply (l r : Ring) :
    (reply (R^[2] l) (R^[2] r) ≠ reply (R^[4] l) (R^[4] r)) ↔
      Held (R^[2] l) ∨ Held (R^[2] r) := by
  obtain ⟨le,ls,lf⟩ := marker l
  obtain ⟨_,_,rf⟩ := marker r
  change (reply (R (R l)) (R (R r)) ≠ reply (R (R (R (R l)))) (R (R (R (R r))))) ↔ Held (R (R l)) ∨ Held (R (R r))
  unfold reply
  rw [← le]
  by_cases h : (R (R l)).2 2 = (R (R l)).2 3
  · have no : ¬ Held (R (R l)) := fun hp => (ls.mpr hp) h
    simpa only [h,beq_self_eq_true,ite_true,no,false_or] using rf
  · have yes : Held (R (R l)) := ls.mp h
    simp [h,lf.mpr yes,yes]

def conjunction (a b : Expr) := Expr.cross (.beside (.cross a) (.cross b))

/-- Majority of (not first gate 2), first gate 3, and second gate 3.
The original marks language implements AND by crossing a pair of crosses. -/
def answerExpr : Expr :=
  let x := Expr.cross (.var 5)
  let y := Expr.var 6
  let z := Expr.var 15
  .beside (conjunction x y) (conjunction (.beside x y) z)

def answerWire : Wire twoModulators.dims :=
  (fun i => if i.val = 0 then answerExpr else .var i.val,
   fun j => if j.val = 0 then .cross .blank else .var (2 + j.val))

def answerFrag : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators answerWire)
def answer (s : St gTwo) := act answerFrag s

theorem written_side (s : St gTwo) :
    (dMarksTwo 0).val (answer s) = reply (readsCell (firstOf s.2)) (readsCell (secondOf s.2)) := by
  let a := value (s.2.2 3)
  let b := value (s.2.2 4)
  let c := value (s.2.2 13)
  change ((!((!(!a)) || (!b)) || !((!((!a) || b)) || (!c))) || (!true)) =
    (if a == b then c else b)
  cases a <;> cases b <;> cases c <;> rfl

def probeWord : Word Fr gTwo gTwo :=
  .cons answerFrag (.single (.marks (0,0) (.read twoModulators 0)))

private theorem probe_exact (C : NNReal) (s : St gTwo) :
    InClass C gTwo s ⟨gTwo,probeWord⟩ ↔ (dMarksTwo 0).val (answer s) = true := by
  let w : WordFrom APFMark.Words.Fr twoModulators :=
    ⟨twoModulators,.cons (.wire twoModulators answerWire) (.single (.read twoModulators 0))⟩
  change InClass C gTwo s ⟨_,liftMarks (0,0) w.2⟩ ↔ _
  rw [ReturnTest.marks_test,APFMark.Words.a_word_can_follow_exactly_when_it_runs]
  constructor
  · rintro ⟨_,_,⟨_,rfl⟩,_,⟨read,_⟩,_⟩
    change value ((answer s).2.1 0) = true at read
    change (value ((answer s).2.1 0) || (!true)) = true
    simpa using read
  · intro read
    refine ⟨_,_,⟨trivial,rfl⟩,_,⟨?_,rfl⟩,rfl⟩
    change value ((answer s).2.1 0) = true
    change (value ((answer s).2.1 0) || (!true)) = true at read
    simpa using read

/-- One original word separates the two visits to the same drive configuration exactly
when their entire physical classes differ, for every coupled preparation. -/
theorem fixed_probe_detects_half_return (C : NNReal) (x : St gTwo) :
    (¬ (InClass C gTwo (orbit 2 x) ⟨gTwo,probeWord⟩ ↔
        InClass C gTwo (orbit 4 x) ⟨gTwo,probeWord⟩)) ↔ carrier C x 4 ≠ carrier C x 2 := by
  rw [probe_exact,probe_exact,written_side,written_side]
  rw [(orbit_reads x 2).1,(orbit_reads x 2).2,(orbit_reads x 4).1,(orbit_reads x 4).2]
  have h := half_cycle_reply (readsCell (firstOf x.2)) (readsCell (secondOf x.2))
  have b : ∀ u v : Bool, (¬ (u = true ↔ v = true)) ↔ u ≠ v := by decide
  rw [b,h,(physical_period C x).2.2,(orbit_reads x 2).1,(orbit_reads x 2).2]

def answerServe (p : V3) : Word Fr gTwo gTwo := .cons answerFrag (pKeepTwo p).val.2

theorem answer_serves (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) :
    Executes step (answerServe p) s (ServingMotion.finish (answer s)) ∧
    InClass C gTwo s ⟨gTwo,answerServe p⟩ ∧
    resource gTwo ⟨gTwo,answerServe p⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,answerServe p⟩) = 3 := by
  have run : Executes step (answerServe p) s (ServingMotion.finish (answer s)) :=
    ⟨_,⟨trivial,rfl⟩,(ServingMotion.executes_iff p _ _).mpr ⟨paid,rfl⟩⟩
  have bill : resource gTwo ⟨gTwo,answerServe p⟩ = resource gTwo (pKeepTwo p).val := by
    change keptFrag gTwo _ _ answerFrag ∪ resource gTwo (pKeepTwo p).val = _
    rw [ServingMotion.original_records]
    apply Finset.union_eq_right.mpr
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  exact ⟨run,⟨⟨_,run⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,bill,
    (congrArg (calibration gTwo) bill).trans (ServingMotion.exact_bill p)⟩

#print axioms written_side
#print axioms fixed_probe_detects_half_return
#print axioms answer_serves

/-- Cross the first listed own mark. The reported bit is changed either way,
while the ring and the other place's cells are left as drawn. -/
def disturbWire : Wire twoModulators.dims :=
  (fun i => if i.val = 0 then .cross (.var 0) else .var i.val,
   fun j => .var (2 + j.val))

def disturb : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators disturbWire)

theorem same_response_restores_both_values (x : St gTwo) :
    (dMarksTwo 0).val (act disturb (answer x)) = !((dMarksTwo 0).val (answer x)) ∧
      answer (act disturb (answer x)) = answer x := by
  constructor
  · change ((! (value ((answer x).2.1 0))) || (!true)) =
      !(value ((answer x).2.1 0) || (!true))
    simp
  · refine Prod.ext rfl (Prod.ext (funext ?_) (funext ?_)) <;> intro i <;> fin_cases i <;> rfl

def cycleServe (p : V3) : Word Fr gTwo gTwo :=
  .cons answerFrag (.cons disturb (answerServe p))

/-- A single admitted history writes the selected phase answer into a listed
distinction, crosses that distinction, restores the very same raw report state,
then executes the entire original serving process for the original three records. -/
theorem full_restoration (C : NNReal) (hc : 1 ≤ C) (p : V3) (x : St gTwo)
    (paid : x.1.1 (pairKey p) = true) :
    Executes step (cycleServe p) x (ServingMotion.finish (answer x)) ∧
    InClass C gTwo x ⟨gTwo,cycleServe p⟩ ∧
    resource gTwo ⟨gTwo,cycleServe p⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,cycleServe p⟩) = 3 := by
  let damaged := act disturb (answer x)
  have repair := answer_serves C hc p damaged paid
  have back : answer damaged = answer x := (same_response_restores_both_values x).2
  rw [back] at repair
  have run : Executes step (cycleServe p) x (ServingMotion.finish (answer x)) :=
    ⟨_,⟨trivial,rfl⟩,_,⟨trivial,rfl⟩,repair.1⟩
  have inside (w : Wire twoModulators.dims) : keptFrag gTwo _ _ (Fr.marks (0,0) (.wire twoModulators w))
      ⊆ resource gTwo (pKeepTwo p).val := by
    rw [ServingMotion.original_records]
    intro r hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have bill : resource gTwo ⟨gTwo,cycleServe p⟩ = resource gTwo (pKeepTwo p).val := by
    change keptFrag gTwo _ _ answerFrag ∪ (keptFrag gTwo _ _ disturb ∪ resource gTwo ⟨gTwo,answerServe p⟩) = _
    rw [repair.2.2.1]
    have cut : keptFrag gTwo gTwo gTwo disturb ∪ resource gTwo (pKeepTwo p).val = _ :=
      Finset.union_eq_right.mpr (inside disturbWire)
    rw [cut]
    exact Finset.union_eq_right.mpr (inside answerWire)
  exact ⟨run,⟨⟨_,run⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,bill,
    (congrArg (calibration gTwo) bill).trans (ServingMotion.exact_bill p)⟩

#print axioms same_response_restores_both_values
#print axioms full_restoration


/-- The two test cuts have precisely the same drive readings. This includes a
blank at both cuts for each modulator whose original drive was blank. -/
theorem equal_drives (x : St gTwo) :
    (readsCell (firstOf (orbit 2 x).2)).1 = (readsCell (firstOf x.2)).1 ∧
    (readsCell (secondOf (orbit 2 x).2)).1 = (readsCell (secondOf x.2)).1 ∧
    (readsCell (firstOf (orbit 4 x).2)).1 = (readsCell (firstOf x.2)).1 ∧
    (readsCell (secondOf (orbit 4 x).2)).1 = (readsCell (secondOf x.2)).1 := by
  rw [(orbit_reads x 2).1,(orbit_reads x 2).2,(orbit_reads x 4).1,(orbit_reads x 4).2]
  have two (z : Ring) : (R^[2] z).1 = z.1 := Bool.not_not _
  have four (z : Ring) : (R^[4] z).1 = z.1 := (two (R^[2] z)).trans (two z)
  exact ⟨two _,two _,four _,four _⟩

#print axioms equal_drives


/-- The complete word can start at the common preparation. The knocks used to
reach either sampling cut are included in the same whole bill. -/
theorem from_original_start (C : NNReal) (hc : 1 ≤ C) (p : V3) (x : St gTwo)
    (paid : x.1.1 (pairKey p) = true) (n : Nat) :
    let w := afterKnocks n (cycleServe p)
    Executes step w x (ServingMotion.finish (answer (orbit n x))) ∧
    InClass C gTwo x ⟨gTwo,w⟩ ∧
    resource gTwo ⟨gTwo,w⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,w⟩) = 3 := by
  have book (k : Nat) (s : St gTwo) : (orbit k s).1.1 = s.1.1 := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => exact ih (act knock s)
  have atCut : (orbit n x).1.1 (pairKey p) = true := (congrFun (book n x) _).trans paid
  obtain ⟨repair,_,bill,_⟩ := full_restoration C hc p (orbit n x) atCut
  have run := (execution_after_knocks n (cycleServe p) x _).mpr repair
  have covered (k : Nat) :
      resource gTwo ⟨gTwo,afterKnocks k (cycleServe p)⟩ = resource gTwo (pKeepTwo p).val := by
    induction k with
    | zero => exact bill
    | succ k ih =>
      change keptFrag gTwo gTwo gTwo knock ∪ resource gTwo ⟨gTwo,afterKnocks k (cycleServe p)⟩ = _
      rw [ih,ServingMotion.original_records]
      apply Finset.union_eq_right.mpr
      intro r hr
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  exact ⟨run,⟨⟨_,run⟩,covered n ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,
    covered n,(congrArg (calibration gTwo) (covered n)).trans (ServingMotion.exact_bill p)⟩

#print axioms from_original_start

end APFOne.PhaseResponse
