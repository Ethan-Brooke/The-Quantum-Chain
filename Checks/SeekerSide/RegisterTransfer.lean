import PortChannels
import Definitions.Def_APFOne_TheQuarterWordsRawInstrumentAtEverySituationItsBranchesTheirMapsTheirNextSituationsAndTheMapsAtTheClassPlaces
import Definitions.Def_APFSib_TheMeetingHeldTheParityQuarterTurnOnTwoNumbersCornersAndTheWorldOfTwoCarriersAndTwoHelpersWhoseMeetingsAreHeldOrRead

/-! Two different outcomes of the same actual quarter instrument at the origin. -/
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4000000
noncomputable section
open APFPaper6.TurnRule3 APFSib.WorldInst APFSib.WorldJoin APFSib.Steering
open APFOne.QuarterWord APFOne.QuarterRaw APFSib.ResWorld APFSib.CZResource
open APFSib.MTree APFSib.HoldWorld APFSib.Fragment Matrix

namespace APFOne.RegisterTransfer

def origin : V3 := ⟨0, 0, 0⟩
def start : Sit := (true, 0, origin)
def finish : Sit := (false, 1, origin)
def X : M2 := !![0,1;1,0]

private theorem coin : readCoin 0 origin = ⟨0,1,1,0⟩ := by decide +kernel

private theorem ints25 :
    (qwFour 0 origin false APFBridge.e1 ⟨0,1,1,0⟩ ⟨-1,-2,1⟩ origin).2 = ⟨0,0,1,0⟩ ∧
    (qwFour 0 origin false APFBridge.e2 ⟨0,1,1,0⟩ ⟨-1,-2,1⟩ origin).2 = ⟨1,0,0,0⟩ := by
  decide +kernel

private theorem ints19 :
    (qwFour 0 origin true APFBridge.e1 ⟨0,1,1,0⟩ ⟨-1,2,1⟩ origin).1 = ⟨-1,0,0,0⟩ ∧
    (qwFour 0 origin true APFBridge.e2 ⟨0,1,1,0⟩ ⟨-1,2,1⟩ origin).1 = ⟨0,0,-1,0⟩ := by
  decide +kernel

theorem raw25 : (quarterRaw start).K (25 : Fin 32) = scale 48 • X := by
  change scale 48 • branchMapSecond (fun v => qwFour 0 origin false v (readCoin 0 origin))
    ⟨-1,-2,1⟩ origin false = _
  rw [coin]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [branchMapSecond, APFBridge.cpart, ints25.1, ints25.2, X]

theorem raw19 : (quarterRaw start).K (19 : Fin 32) = scale 48 • (-(1 : M2)) := by
  change scale 48 • branchMapSecond (fun v => qwFour 0 origin true v (readCoin 0 origin))
    ⟨-1,2,1⟩ origin true = _
  rw [coin]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [branchMapSecond, APFBridge.cpart, ints19.1, ints19.2, Matrix.one_apply]

theorem same_finish :
    (quarterRaw start).next (25 : Fin 32) = finish ∧ (quarterRaw start).next (19 : Fin 32) = finish := by
  decide +kernel

theorem branch_scale : Complex.normSq (scale 48) = 1 / 48 := by
  rw [scale, Complex.normSq_ofReal]
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 48 by norm_num)
  rw [← _root_.mul_inv_rev, ← sq, h]
  norm_num

/-- The four-register operator for the 25th branch acts on carrier zero and
is the identity on each of the other three register coordinates. -/
theorem carried_X (t c d : Fin 2) (h h' : Fin 2 × Fin 2) (t' : Fin 2) :
    onWay4 0 ((quarterRaw start).K (25 : Fin 32)) ((d,t'),h') ((c,t),h) =
      if t' = t ∧ h' = h then scale 48 * X d c else 0 := by
  rw [raw25]
  have key :
      (∀ k : Fin 4, k ≠ 0 → side4 k ((d,t'),h') = side4 k ((c,t),h)) ↔ t' = t ∧ h' = h := by
    constructor
    · intro a
      exact ⟨a 1 (by decide), Prod.ext (a 2 (by decide)) (a 3 (by decide))⟩
    · rintro ⟨rfl,rfl⟩ k hk
      fin_cases k <;> first | rfl | exact False.elim (hk rfl)
  simp only [onWay4, Matrix.of_apply, key]
  change (scale 48 * X d c) * (if t' = t ∧ h' = h then 1 else 0) = _
  by_cases e : t' = t ∧ h' = h <;> simp [e]

/-- An actual one-step tree built from these native raw branch operators, with other
three situations and their components unchanged. -/
def rawLift (s : Fin 4 → Sit) : InstM W4 (Fin 4 → Sit) :=
  ⟨(quarterRaw (s 0)).n, fun j => onWay4 0 ((quarterRaw (s 0)).K j),
    fun j => Function.update s 0 ((quarterRaw (s 0)).next j)⟩

def oneStep (s : Fin 4 → Sit) :
    TreeM (fun _ : Fin 4 → Sit => Unit) (fun q _ => rawLift q) s :=
  .step s () (fun j => .done ((rawLift s).next j))

def branchLeaf (s : Fin 4 → Sit) (j : Fin 32) : Fin (leafNM (oneStep s)) :=
  finSigmaFinEquiv (n := fun _ : Fin 32 => 1) ⟨j,(0 : Fin 1)⟩

theorem native_leaf (s : Fin 4 → Sit) (j : Fin 32) :
    leafKM (oneStep s) (branchLeaf s j) = onWay4 0 ((quarterRaw (s 0)).K j) ∧
    leafEndM (oneStep s) (branchLeaf s j) = Function.update s 0 ((quarterRaw (s 0)).next j) := by
  let e := finSigmaFinEquiv (n := fun _ : Fin 32 => 1)
  have chosen : (e.symm (e ⟨j,0⟩)).1 = j := by rw [Equiv.symm_apply_apply]
  change 1 * onWay4 0 ((quarterRaw (s 0)).K (e.symm (e ⟨j,0⟩)).1) = _ ∧
    Function.update s 0 ((quarterRaw (s 0)).next (e.symm (e ⟨j,0⟩)).1) = _
  rw [chosen, one_mul]
  exact ⟨rfl,rfl⟩

/-- The underlying instrument is normalized in Builder pass 297 by
`APFOne.QuarterRaw.quarterRaw_sum`, whose statement is the argument below. -/
def normalized (s : Sit)
    (mass : ∑ j, ((quarterRaw s).K j)ᴴ * (quarterRaw s).K j = 1) : Inst Sit :=
  ⟨(quarterRaw s).n, (quarterRaw s).K, (quarterRaw s).next, mass⟩

/-- The one-step raw lift is exactly Sib's existing held-or-read world's local action
on carrier zero, for any concrete meeting rule. No meeting or other-register act is used. -/
theorem actual_register_instrument
    (mass : ∀ s : Sit, ∑ j, ((quarterRaw s).K j)ᴴ * (quarterRaw s).K j = 1)
    (meets : Sit → Sit → Bool) (s : Fin 4 → Sit) :
    jsem4H (A := fun _ => Unit) (fun q _ => normalized q (mass q)) meets s
      (.inl (.inl ⟨0, ()⟩)) = rawLift s := rfl

/-- Both recorded outcomes have the same effect on every input density matrix.
In particular each one occurs with weight 1/48 on a normalized carrier. -/
theorem two_effects :
    (let K := (quarterRaw start).K (25 : Fin 32); Kᴴ * K = (1 / 48 : ℂ) • (1 : M2)) ∧
    (let K := (quarterRaw start).K (19 : Fin 32); Kᴴ * K = (1 / 48 : ℂ) • (1 : M2)) := by
  have hs : star (scale 48) * scale 48 = (1 / 48 : ℂ) := by
    calc
      _ = (Complex.normSq (scale 48) : ℂ) := Complex.normSq_eq_conj_mul_self.symm
      _ = _ := by rw [branch_scale]; norm_num
  have scaled (V : M2) (hv : Vᴴ * V = 1) :
      (scale 48 • V)ᴴ * (scale 48 • V) = (1 / 48 : ℂ) • (1 : M2) := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hv, hs]
  have hx : Xᴴ * X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  dsimp only
  rw [raw25, raw19]
  exact ⟨scaled X hx, scaled _ (by simp)⟩

/-- Another record of this same physical word exchanges the two basis amplitudes
with opposite imaginary coefficients. -/
theorem raw27 :
    (quarterRaw start).K (27 : Fin 32) = scale 48 • (!![0,-Complex.I;Complex.I,0] : M2) := by
  have cols :
      (qwFour 0 origin false APFBridge.e1 ⟨0,1,1,0⟩ ⟨-1,2,1⟩ origin).1 = ⟨0,0,0,1⟩ ∧
      (qwFour 0 origin false APFBridge.e2 ⟨0,1,1,0⟩ ⟨-1,2,1⟩ origin).1 = ⟨0,-1,0,0⟩ := by
    decide +kernel
  change scale 48 • branchMapSecond (fun v => qwFour 0 origin false v (readCoin 0 origin))
    ⟨-1,2,1⟩ origin true = _
  rw [coin]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [branchMapSecond, APFBridge.cpart, cols.1, cols.2]

/-- The two original port candidates occur as register maps on different records.
The minus sign in the second equality is a global factor, and both leaf situations agree. -/
theorem both_calibrations :
    (quarterRaw start).K (25 : Fin 32) = scale 48 • PortChannels.M 1 ∧
    (quarterRaw start).K (27 : Fin 32) = scale 48 • (-PortChannels.M Complex.I) ∧
    (quarterRaw start).next (27 : Fin 32) = finish := by
  rw [raw25, raw27]
  refine ⟨?_, ?_, by decide +kernel⟩
  · congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, PortChannels.M]
  · congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [PortChannels.M]

end APFOne.RegisterTransfer

#print axioms APFOne.RegisterTransfer.raw25
#print axioms APFOne.RegisterTransfer.raw19
#print axioms APFOne.RegisterTransfer.same_finish
#print axioms APFOne.RegisterTransfer.branch_scale
#print axioms APFOne.RegisterTransfer.carried_X
#print axioms APFOne.RegisterTransfer.native_leaf
#print axioms APFOne.RegisterTransfer.actual_register_instrument
#print axioms APFOne.RegisterTransfer.two_effects
#print axioms APFOne.RegisterTransfer.raw27
#print axioms APFOne.RegisterTransfer.both_calibrations
