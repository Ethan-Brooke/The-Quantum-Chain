import ReciprocalPair
import Mathlib.Dynamics.PeriodicPts.Defs

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
open APFPaper5.K1.SideAndRing APFOne.ReciprocalPair
open APFOne.GateSymmetry (two)
namespace APFOne.GateGap

private abbrev K := APFPaper5.K1.SideAndRing.knock
private abbrev P := RingBasin.Packed
private abbrev S := RingBasin.step

/-- Free interval counted in ordinary driven knocks, not in internal gate ticks. -/
def elapsed (i j : Fin 8) (n : Nat) (z : Ring) :=
  two (U j (K^[n] (U i (two z))))

private def representative (n : Nat) := if n < 2 then n else 2 + (n-2) % 4

private theorem bounded (z : Ring) (n : Nat) : K^[n] z = K^[representative n] z := by
  unfold representative
  split
  · rfl
  · rename_i h
    have cycle : Function.IsPeriodicPt K 4 (K^[2] z) := (RingBasin.after_two z).1
    have e := (cycle.iterate_mod_apply (n-2)).symm
    calc
      K^[n] z = K^[((n-2)+2)] z := congrArg (fun k => K^[k] z) (by omega)
      _ = K^[n-2] (K^[2] z) := Function.iterate_add_apply .. 
      _ = K^[(n-2)%4] (K^[2] z) := e
      _ = K^[2+(n-2)%4] z := by rw [Nat.add_comm 2,Function.iterate_add_apply]

private def rows : List P := [(false,0),(false,255),(true,0),(true,238),
  (false,73),(false,148),(true,100),(true,138)]
private def applyGate (i : Fin 8) (v : P) := RingBasin.encode (U i (RingBasin.decode v))
private def finish (i j : Fin 8) (k : Nat) (v : P) :=
  S (S (applyGate j (S^[k] (applyGate i v))))

private theorem read_iterate (v : P) (k : Nat) : RingBasin.decode (S^[k] v) = K^[k] (RingBasin.decode v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',RingBasin.decode_step,ih]
private theorem correspondence (i j : Fin 8) (k : Nat) (v : P) :
    RingBasin.decode (finish i j k v) = two (U j (K^[k] (U i (RingBasin.decode v)))) := by
  simp only [finish,two,RingBasin.decode_step,applyGate,RingBasin.decode_encode,read_iterate]

private theorem terminal (z : Ring) :
    let v := S (S (RingBasin.encode z))
    v ∈ rows ∧ RingBasin.decode v = two z := by
  let v := S (S (RingBasin.encode z))
  have table : ∀ d : Bool, ∀ k : Fin 256, let t : P := (d,BitVec.ofNat 8 k.val)
    (RingBasin.settledCode t || RingBasin.shortCode t) = true → t ∈ rows := by decide +kernel
  have inside : v ∈ rows := by
    simpa using table v.1 ⟨v.2.toNat,v.2.isLt⟩ (by simpa using RingBasin.terminal_cases (RingBasin.encode z))
  exact ⟨inside,by simp only [two,RingBasin.decode_step,RingBasin.decode_encode]⟩

private theorem admissible_index (n : Nat) : representative n < 6 ∧ representative n % 2 = n % 2 := by
  unfold representative; split <;> omega

/-- For an arbitrary separation, universal preparation is possible precisely at the
intrinsic reciprocal pair, with the two visits on opposite drive values. -/
theorem all_inputs_iff (i j : Fin 8) (n : Nat) :
    (∀ z, held (elapsed i j n z)) ↔ innerPair i = true ∧ innerPair j = true ∧ n % 2 = 1 := by
  let k : Fin 6 := ⟨representative n,(admissible_index n).1⟩
  have parity : k.val % 2 = n % 2 := (admissible_index n).2
  have positive : ∀ a b : Bool, ∀ k : Fin 6, k.val % 2 = 1 →
      rows.all (fun v => RingBasin.settledCode (finish (pickGate a) (pickGate b) k.val v)) = true := by decide +kernel
  have test : ∀ i j : Fin 8, ∀ k : Fin 6,
      rows.all (fun v => RingBasin.settledCode (finish i j k.val (S (S v)))) =
      (innerPair i && innerPair j && (k.val % 2 == 1)) := by decide +kernel
  have atIndex (z : Ring) : elapsed i j n z = two (U j (K^[k.val] (U i (two z)))) :=
    congrArg (fun t => two (U j t)) (bounded (U i (two z)) n)
  constructor
  · intro h
    have pass : rows.all (fun v => RingBasin.settledCode (finish i j k.val (S (S v)))) = true := by
      apply List.all_eq_true.mpr
      intro v _
      apply (RingBasin.count_test_iff_held _).mpr
      rw [correspondence,RingBasin.decode_step,RingBasin.decode_step]
      exact (atIndex (RingBasin.decode v)) ▸ h _
    rw [test] at pass
    simpa [parity,and_assoc] using pass
  · rintro ⟨hi,hj,odd⟩ z
    obtain ⟨a,ha⟩ : ∃ a, pickGate a = i := by
      rcases (pair_from_wiring.1 _).mp hi with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    obtain ⟨b,hb⟩ : ∃ b, pickGate b = j := by
      rcases (pair_from_wiring.1 _).mp hj with rfl|rfl
      · exact ⟨false,rfl⟩
      · exact ⟨true,rfl⟩
    obtain ⟨member,cut⟩ := terminal z
    have h := (List.all_eq_true.mp (positive a b k (parity.trans odd))) _ member
    have fixed := (RingBasin.count_test_iff_held _).mp h
    rw [ha,hb,correspondence,cut] at fixed
    exact (atIndex z).symm ▸ fixed

/-- One isolated gate visit at any predetermined point, even at any chosen
address, cannot guarantee the long sector for all original preparations. -/
theorem one_visit_insufficient (i : Fin 8) (m n : Nat) :
    ∃ z : Ring, ¬ held (two (K^[n] (U i (K^[m] z)))) := by
  let t := RingBasin.decode (false,255)
  have periodic : Function.IsPeriodicPt K 2 t := by
    change two t = t
    apply Prod.ext
    · rfl
    · funext j; fin_cases j <;> rfl
  let z := K^[m] t
  have arrive : K^[m] z = t := by
    change K^[m] (K^[m] t) = t
    rw [←Function.iterate_add_apply,←Nat.two_mul]
    exact periodic.mul_const m
  refine ⟨z,?_⟩
  rw [arrive]
  let k : Fin 6 := ⟨representative n,(admissible_index n).1⟩
  have bad : ∀ i : Fin 8, ∀ k : Fin 6,
      RingBasin.settledCode (S (S (S^[k.val] (applyGate i (false,255))))) = false := by decide +kernel
  intro h
  have h' : held (two (K^[k.val] (U i t))) :=
    (congrArg (fun y => held (two y)) (bounded (U i t) n)).mp h
  have bridge : RingBasin.decode (S (S (S^[k.val] (applyGate i (false,255))))) = two (K^[k.val] (U i t)) := by
    simp only [two,RingBasin.decode_step,read_iterate,applyGate,RingBasin.decode_encode,t]
  exact Bool.noConfusion ((bad i k).symm.trans ((RingBasin.count_test_iff_held _).mpr (bridge.symm ▸ h')))

#print axioms all_inputs_iff
#print axioms one_visit_insufficient
end APFOne.GateGap
