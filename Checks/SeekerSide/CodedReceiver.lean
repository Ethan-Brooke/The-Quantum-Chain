import RegisterTransfer

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
noncomputable section
open APFSib.Place APFSib.Steering APFSib.CZResource APFSib.ResWorld APFSib.MTree
open APFSib.Fragment APFSib.WorldInst APFSib.WorldJoin APFOne.QuarterWord APFOne.QuarterRaw
open Matrix APFOne.RegisterTransfer
open APFOne.TicksBeforePair (site)

namespace APFOne.CodedReceiver

abbrev Corners := Ix → ℂ
abbrev Vector := W4 → ℂ

/-- Selector zero holds the two owner vectors on opposite modes. Selector
one holds the third vector on the normalized positive eigenline of X. -/
def encode (l r s : Corners) : Vector := fun w =>
  if w.1.2 = 0 then (if w.1.1 = 0 then l w.2 else r w.2) else scale 2 * s w.2

theorem scale_two : Complex.normSq (scale 2) = 1/2 := by
  rw [scale,Complex.normSq_ofReal]
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [← _root_.mul_inv_rev,← sq,h]
  norm_num

theorem corner_weight (l r s : Corners) (h : Ix) :
    (∑ c : Fin 2, ∑ t : Fin 2, Complex.normSq (encode l r s ((c,t),h))) =
      Complex.normSq (l h) + Complex.normSq (r h) + Complex.normSq (s h) := by
  simp [encode,Fin.sum_univ_two,Complex.normSq_mul,scale_two]
  ring

theorem phase_equivariant (g : ℂ) (l r s : Corners) :
    encode (g • l) (g • r) (g • s) = g • encode l r s := by
  funext w
  rcases w with ⟨⟨c,t⟩,h⟩
  fin_cases c <;> fin_cases t <;> simp [encode,smul_eq_mul] <;> ring

theorem faithful {l r s l' r' s' : Corners} :
    encode l r s = encode l' r' s' ↔ l = l' ∧ r = r' ∧ s = s' := by
  constructor
  · intro same
    have nonzero : scale 2 ≠ 0 := by
      intro zero
      have impossible := scale_two
      rw [zero] at impossible
      norm_num at impossible
    refine ⟨funext fun h => congrFun same ((0,0),h),
      funext fun h => congrFun same ((1,0),h),funext fun h => ?_⟩
    exact mul_left_cancel₀ nonzero (congrFun same ((0,1),h))
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private theorem coefficient (M : M2) (c d t u : Fin 2) (h k : Ix) :
    onWay4 0 M ((d,u),k) ((c,t),h) = if u = t ∧ k = h then M d c else 0 := by
  have key : (∀ i : Fin 4, i ≠ 0 → side4 i ((d,u),k) = side4 i ((c,t),h)) ↔ u = t ∧ k = h := by
    constructor
    · intro a
      exact ⟨a 1 (by decide),Prod.ext (a 2 (by decide)) (a 3 (by decide))⟩
    · rintro ⟨rfl,rfl⟩ i hi
      fin_cases i <;> first | rfl | exact False.elim (hi rfl)
  simp only [onWay4,Matrix.of_apply,key]
  change M d c * (if u = t ∧ k = h then 1 else 0) = _
  by_cases e : u = t ∧ k = h <;> simp [e]

private theorem two_rows (M : M2) (v : Vector) (c t : Fin 2) (h : Ix) :
    (onWay4 0 M *ᵥ v) ((c,t),h) =
      M c 0 * v ((0,t),h) + M c 1 * v ((1,t),h) := by
  rcases h with ⟨a,b⟩
  fin_cases t <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_two,coefficient]

def branch (j : Fin 32) (v : Vector) : Vector := onWay4 0 ((quarterRaw start).K j) *ᵥ v

theorem branch25 (l r s : Corners) :
    branch 25 (encode l r s) = scale 48 • encode r l s := by
  funext w
  rcases w with ⟨⟨c,t⟩,h⟩
  unfold branch
  rw [two_rows,raw25]
  fin_cases c <;> fin_cases t <;> simp [X,encode,smul_eq_mul]

theorem branch19 (l r s : Corners) :
    branch 19 (encode l r s) = (-scale 48) • encode l r s := by
  funext w
  rcases w with ⟨⟨c,t⟩,h⟩
  unfold branch
  rw [two_rows,raw19]
  fin_cases c <;> fin_cases t <;> simp [encode,smul_eq_mul]

/-- These are leaf actions of the existing raw one-step register instrument. -/
theorem leaf_actions (σ : Fin 4 → Sit) (atOrigin : σ 0 = start) (l r s : Corners) :
    leafKM (oneStep σ) (branchLeaf σ 25) *ᵥ encode l r s = scale 48 • encode r l s ∧
    leafKM (oneStep σ) (branchLeaf σ 19) *ᵥ encode l r s = (-scale 48) • encode l r s := by
  rw [(native_leaf σ 25).1,(native_leaf σ 19).1,atOrigin]
  exact ⟨branch25 _ _ _,branch19 _ _ _⟩

/-- Fixed extraction from the two actual port sockets and the first grid's
persistent source site. All three components use the same four complex corners. -/
def represented (x : PortExchange.PairState) :=
  encode (toC (TwistedExchange.atPort x.1)) (toC (TwistedExchange.atPort x.2))
    (toC (x.1.1.2 site site))

theorem encoded_swap (x : PortExchange.PairState) :
    branch 25 (represented x) = scale 48 • represented (PortExchange.swap x) := by
  rw [represented,branch25]
  congr 1

/-- Inputs are the original B06 signal finish and the actual billed emitter
finish. The three complex vectors are the entire port and source joints. -/
theorem actual_source (r a b : Bool) :
    represented (JointObservation.input r a b) =
      encode (toC APFPaper6.TwoWaysGrid.zeroJ) (toC SpatialReceiver.reference) (toC (SpatialReceiver.signal r)) := by
  have lit : (ReferenceEmitter.endState b).1.2 SpatialReceiver.port site = SpatialReceiver.reference := by
    rw [ReferenceEmitter.output_field]
    rfl
  have signal : (GridFollower.terminal r a).1.2 site site = SpatialReceiver.signal r := by
    rw [SpatialReceiver.actual_signal]
    rfl
  change encode (toC ((GridFollower.terminal r a).1.2 SpatialReceiver.port site))
    (toC ((ReferenceEmitter.endState b).1.2 SpatialReceiver.port site))
    (toC ((GridFollower.terminal r a).1.2 site site)) = _
  rw [(SpatialReceiver.only_reference_changes r a).2.1,lit,signal]

theorem actual_contact (r a b : Bool) :
    let x := JointObservation.input r a b
    branch 25 (represented x) = scale 48 • represented (PortExchange.swap x) ∧
    branch 19 (represented x) = (-scale 48) • represented x ∧
    (PortExchange.swap x).1 = SpatialReceiver.loaded r a := by
  dsimp only
  exact ⟨encoded_swap _,branch19 _ _ _,JointObservation.loaded r a b⟩

#print axioms faithful
#print axioms phase_equivariant
#print axioms corner_weight
#print axioms leaf_actions
#print axioms actual_source
#print axioms actual_contact
end APFOne.CodedReceiver
