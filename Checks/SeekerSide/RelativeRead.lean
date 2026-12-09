import RelativeRecombination

set_option autoImplicit false
set_option maxRecDepth 8000
open APFPaper1.Continuation APFPaper6.TurnRule3 APFMark.Inside LawsOfForm APFOne.TurnWriter
open APFOne.RelativeRecombination (represented shifted)

namespace APFOne.RelativeRead

abbrev Outputs := Bool × Bool
def outs (s : APFMark.Inside.St modulator) : Outputs := ((readsCell s).2 3,(readsCell s).2 7)
def quarter (u : Outputs) : Outputs := (!u.2,u.1)

def compareBits (a b : Outputs) : Outputs :=
  if a.1 == a.2 then (a.1 == b.1,a.1 == b.2) else (a.2 == b.2,a.1 == b.1)

def code (s : St gTwo) := compareBits (outs (firstOf s.2)) (outs (secondOf s.2))
def sign (b : Bool) : ℝ := if b then 1 else -1

/-- These two Boolean records determine both of the builder's signed K3 cross terms. -/
theorem codes_cross (s : St gTwo) :
    APFPaper5.K3.crossRe (represented s) = sign (code s).1 + sign (code s).2 ∧
    APFPaper5.K3.crossIm (represented s) = sign (code s).1 - sign (code s).2 := by
  let a := outs (firstOf s.2)
  let b := outs (secondOf s.2)
  change signOf a.1 * signOf b.1 + signOf a.2 * signOf b.2 =
    sign (compareBits a b).1 + sign (compareBits a b).2 ∧
    signOf a.2 * signOf b.1 - signOf a.1 * signOf b.2 =
    sign (compareBits a b).1 - sign (compareBits a b).2
  have table : ∀ (u v : Outputs), signOf u.1 * signOf v.1 + signOf u.2 * signOf v.2 =
    sign (compareBits u v).1 + sign (compareBits u v).2 ∧
    signOf u.2 * signOf v.1 - signOf u.1 * signOf v.2 =
    sign (compareBits u v).1 - sign (compareBits u v).2 := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num [compareBits,signOf,sign]
  exact table a b

private abbrev Held (z : APFMark.Inside.St modulator) := APFPaper5.K1.SideAndRing.held (readsCell z)

private theorem outputs_turn (z : APFMark.Inside.St modulator) (h : Held z) :
    outs (knockIn cellIn z) = quarter (outs z) :=
  let u := with_the_ring_settled_one_knock_is_a_quarter_turn_of_the_two_outputs z h
  Prod.ext u.2.1 u.2.2

private theorem outputs_after (z : APFMark.Inside.St modulator) (h : Held z) (n : Nat) :
    outs ((knockIn cellIn)^[n] z) = quarter^[n] (outs z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',outputs_turn _ (with_the_ring_settled_knocks_leave_it_settled n z h),ih]

private theorem together (a b : Outputs) :
    compareBits (quarter a) (quarter b) = compareBits a b := by decide +revert
private theorem right_only (a b : Outputs) :
    compareBits a (quarter b) = quarter (compareBits a b) := by decide +revert

def moved (s : St gTwo) (m n : Nat) : St gTwo :=
  (s.1,knockFirst^[m] (knockSecond^[n] s.2))

private theorem read_moves (s : St gTwo) (m n : Nat)
    (ha : Held (firstOf s.2)) (hb : Held (secondOf s.2)) :
    code (moved s m n) = compareBits (quarter^[m] (outs (firstOf s.2))) (quarter^[n] (outs (secondOf s.2))) := by
  obtain ⟨a,b⟩ := APFMark.Wired.the_two_parts_after_knocks_of_both_places m n s.2
  change compareBits (outs (firstOf (knockFirst^[m] (knockSecond^[n] s.2))))
    (outs (secondOf (knockFirst^[m] (knockSecond^[n] s.2)))) = _
  rw [a,b,outputs_after _ ha,outputs_after _ hb]

theorem diagonal_invariant (s : St gTwo) (m n k : Nat)
    (ha : Held (firstOf s.2)) (hb : Held (secondOf s.2)) :
    code (moved s (m+k) (n+k)) = code (moved s m n) := by
  rw [read_moves _ _ _ ha hb,read_moves _ _ _ ha hb]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show m+(k+1)=(m+k)+1 from rfl,show n+(k+1)=(n+k)+1 from rfl,
      Function.iterate_succ_apply',Function.iterate_succ_apply',together,ih]

/-- Advancing only the second ring by one is an exact quarter of the two record bits.
The first advances may be arbitrarily many, including none. -/
theorem relative_four (s : St gTwo) (m n d : Nat)
    (ha : Held (firstOf s.2)) (hb : Held (secondOf s.2)) :
    code (moved s m (n+d)) = quarter^[d] (code (moved s m n)) := by
  rw [read_moves _ _ _ ha hb,read_moves _ _ _ ha hb]
  induction d with
  | zero => rfl
  | succ d ih => rw [show n+(d+1)=(n+d)+1 from rfl,Function.iterate_succ_apply',
      Function.iterate_succ_apply',right_only,ih]

private def conjE (a b : Expr) := Expr.cross (.beside (.cross a) (.cross b))
private def eqE (a b : Expr) := Expr.beside (conjE a b) (conjE (.cross a) (.cross b))
private def selectE (c a b : Expr) := Expr.beside (conjE c a) (conjE (.cross c) b)

def hiExpr : Expr :=
  selectE (eqE (.var 6) (.var 10)) (eqE (.var 6) (.var 15)) (eqE (.var 10) (.var 19))
def loExpr : Expr :=
  selectE (eqE (.var 6) (.var 10)) (eqE (.var 6) (.var 19)) (eqE (.var 6) (.var 15))

/-- Both inside inputs are set to marked so that each listed side reads precisely
its written Boolean own bit. The four output gates themselves are preserved. -/
def reportWire : Wire twoModulators.dims :=
  (fun i => if i.val = 0 then hiExpr else loExpr,
   fun j => if j.val = 0 ∨ j.val = 9 then .cross .blank else .var (2+j.val))

private abbrev wired (w : Wire twoModulators.dims) : Fr gTwo gTwo := .marks (0,0) (.wire twoModulators w)
def report (s : St gTwo) := act (wired reportWire) s
def reported (s : St gTwo) : Outputs := ((dMarksTwo 0).val s,(dMarksTwo 1).val s)

private def andB (a b : Bool) := !((!a)||(!b))
private def eqB (a b : Bool) := (andB a b)||(andB (!a) (!b))
private def selB (c a b : Bool) := (andB c a)||(andB (!c) b)

theorem reads_relative (s : St gTwo) : reported (report s) = code s := by
  let a := value (s.2.2 4)
  let b := value (s.2.2 8)
  let c := value (s.2.2 13)
  let d := value (s.2.2 17)
  change (selB (eqB a b) (eqB a c) (eqB b d) || (!true),
          selB (eqB a b) (eqB a d) (eqB a c) || (!true)) = compareBits (a,b) (c,d)
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem finish_keeps_code (s : St gTwo) : code (ServingMotion.finish s) = code s := rfl
theorem report_keeps_code (s : St gTwo) : code (report s) = code s := rfl
theorem listed_after_finish (s : St gTwo) : reported (ServingMotion.finish s) = (true,true) :=
  Prod.ext (ServingMotion.finish_side s 0) (ServingMotion.finish_side s 1)

def reportServe (p : V3) : Word Fr gTwo gTwo := .cons (wired reportWire) (pKeepTwo p).val.2

private theorem billed (p : V3) (w : Wire twoModulators.dims) :
    keptFrag gTwo gTwo gTwo (wired w) ⊆ resource gTwo (pKeepTwo p).val := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hr
  rw [ServingMotion.original_records]
  exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem report_serves (C : NNReal) (hc : 1 ≤ C) (p : V3) (s : St gTwo)
    (paid : s.1.1 (pairKey p) = true) :
    Executes step (reportServe p) s (ServingMotion.finish (report s)) ∧
    InClass C gTwo s ⟨gTwo,reportServe p⟩ ∧
    resource gTwo ⟨gTwo,reportServe p⟩ = resource gTwo (pKeepTwo p).val ∧
    calibration gTwo (resource gTwo ⟨gTwo,reportServe p⟩) = 3 := by
  have run : Executes step (reportServe p) s (ServingMotion.finish (report s)) :=
    ⟨_,⟨trivial,rfl⟩,(ServingMotion.executes_iff p _ _).mpr ⟨paid,rfl⟩⟩
  have bill : resource gTwo ⟨gTwo,reportServe p⟩ = resource gTwo (pKeepTwo p).val :=
    Finset.union_eq_right.mpr (billed p reportWire)
  exact ⟨run,⟨⟨_,run⟩,bill ▸ (ServingMotion.admitted_from_start C hc p Finset.univ).2⟩,bill,
    (congrArg (calibration gTwo) bill).trans (ServingMotion.exact_bill p)⟩

#print axioms codes_cross
#print axioms diagonal_invariant
#print axioms relative_four
#print axioms reads_relative
#print axioms report_serves
#print axioms finish_keeps_code
#print axioms listed_after_finish
end APFOne.RelativeRead
