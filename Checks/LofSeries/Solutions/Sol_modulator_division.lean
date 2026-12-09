import Definitions.Def_LawsOfForm_Modulator
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Lean.Elab.Tactic.Omega



set_option autoImplicit false
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
namespace LawsOfForm.CircuitProof

def base8 : Fin 4 → Fin 8 → Bool := ![
  ![false,false,true,false,true,false,false,true],
  ![false,false,true,false,false,true,true,false],
  ![true,false,false,true,false,false,true,false],
  ![false,true,false,true,false,false,false,true]]
def base6 : Fin 4 → Fin 6 → Bool := ![
  ![false,false,true,false,true,false],
  ![false,false,false,true,false,false],
  ![false,true,false,false,false,true],
  ![true,false,false,false,false,true]]
def cycle8 (p : Bool) (i : Fin 4) : Fin 8 → Bool := base8 (i + if p then 2 else 0)
def cycle6 (p : Bool) (i : Fin 4) : Fin 6 → Bool := base6 (i + if p then 2 else 0)

theorem fixed8 : ∀ s : Fin 8 → Bool, eightStep false s = s → s = cycle8 false 0 ∨ s = cycle8 true 0 := by decide
theorem fixed6 : ∀ s : Fin 6 → Bool, sixStep false s = s → s = cycle6 false 0 ∨ s = cycle6 true 0 := by decide

theorem macro8 : ∀ p : Bool, ∀ i : Fin 4,
    settle eightStep (decide (i.val % 2 = 0)) 4 (cycle8 p i) = cycle8 p (i+1) ∧
    eightStep (decide (i.val % 2 = 0)) (cycle8 p (i+1)) = cycle8 p (i+1) := by decide
theorem macro6 : ∀ p : Bool, ∀ i : Fin 4,
    settle sixStep (decide (i.val % 2 = 0)) 4 (cycle6 p i) = cycle6 p (i+1) ∧
    sixStep (decide (i.val % 2 = 0)) (cycle6 p (i+1)) = cycle6 p (i+1) := by decide

theorem settle_after {n : Nat} (step : Bool → (Fin n → Bool) → Fin n → Bool)
    (a : Bool) (s f : Fin n → Bool) (h4 : settle step a 4 s = f) (hf : step a f = f)
    (k : Nat) (hk : 4 ≤ k) : settle step a k s = f := by
  induction k, hk using Nat.le_induction with
  | base => exact h4
  | succ k hk ih => simp only [settle, ih, hf]

theorem phase_add (k j : Nat) : Fin.ofNat 4 (k+j) = Fin.ofNat 4 k + Fin.ofNat 4 j := by
  apply Fin.ext
  change (k+j) % 4 = (k % 4 + j % 4) % 4
  exact Nat.add_mod k j 4

theorem phase_one : Fin.ofNat 4 1 = (1 : Fin 4) := by decide
theorem phase_two : Fin.ofNat 4 2 = (2 : Fin 4) := by decide

theorem trace_cycle {n : Nat} (step : Bool → (Fin n → Bool) → Fin n → Bool)
    (cycle : Bool → Fin 4 → Fin n → Bool)
    (hm : ∀ p : Bool, ∀ i : Fin 4,
      settle step (decide (i.val % 2 = 0)) 4 (cycle p i) = cycle p (i+1) ∧
      step (decide (i.val % 2 = 0)) (cycle p (i+1)) = cycle p (i+1))
    (hold : Nat) (hh : 4 ≤ hold) (p : Bool) (k : Nat) :
    sampledTrace step hold (cycle p 0) k = cycle p (Fin.ofNat 4 k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hp : decide (k % 2 = 0) = decide ((Fin.ofNat 4 k).val % 2 = 0) := by
        congr 1
        apply propext
        change (k % 2 = 0) ↔ ((k % 4) % 2 = 0)
        omega
      rw [sampledTrace, ih, hp]
      have hm := hm p (Fin.ofNat 4 k)
      simpa only [phase_add, phase_one] using settle_after step _ _ _ hm.1 hm.2 hold hh

theorem trace8 (hold : Nat) (hh : 4 ≤ hold) (p : Bool) (k : Nat) :
    sampledTrace eightStep hold (cycle8 p 0) k = cycle8 p (Fin.ofNat 4 k) :=
  trace_cycle eightStep cycle8 macro8 hold hh p k
theorem trace6 (hold : Nat) (hh : 4 ≤ hold) (p : Bool) (k : Nat) :
    sampledTrace sixStep hold (cycle6 p 0) k = cycle6 p (Fin.ofNat 4 k) :=
  trace_cycle sixStep cycle6 macro6 hold hh p k

theorem outputs8 : ∀ p : Bool, ∀ i : Fin 4,
    cycle8 p (i+2) 7 = !(cycle8 p i 7) ∧ cycle8 p (i+1) 7 = cycle8 p i 3 := by decide
theorem outputs6 : ∀ p : Bool, ∀ i : Fin 4,
    cycle6 p (i+2) 5 = !(cycle6 p i 5) ∧ cycle6 p i 4 = cycle6 p i 2 := by decide

theorem period_cast (k : Nat) : Fin.ofNat 4 (k+4) = Fin.ofNat 4 k := by
  apply Fin.ext
  change (k+4) % 4 = k % 4
  omega

theorem first_block {n : Nat} (step : Bool → (Fin n → Bool) → Fin n → Bool)
    (hold : Nat) (s : Fin n → Bool) (t : Nat) (ht : t ≤ hold) :
    tickTrace step hold s t = settle step true t s := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have hd : t / hold = 0 := Nat.div_eq_of_lt (by omega)
      simp only [tickTrace, hd, Nat.zero_mod, decide_true, ih (by omega), settle]

theorem division8 (hold : Nat) (hh : 4 ≤ hold) (p : Bool) (k : Nat) :
    sampledTrace eightStep hold (cycle8 p 0) (k+4) 7 = sampledTrace eightStep hold (cycle8 p 0) k 7 ∧
    sampledTrace eightStep hold (cycle8 p 0) (k+2) 7 = !(sampledTrace eightStep hold (cycle8 p 0) k 7) ∧
    sampledTrace eightStep hold (cycle8 p 0) (k+1) 7 = sampledTrace eightStep hold (cycle8 p 0) k 3 := by
  simp only [trace8 hold hh, period_cast]
  refine ⟨trivial, ?_⟩
  simpa only [phase_add, phase_one, phase_two] using outputs8 p (Fin.ofNat 4 k)

theorem division6 (hold : Nat) (hh : 4 ≤ hold) (p : Bool) (k : Nat) :
    sampledTrace sixStep hold (cycle6 p 0) (k+4) 5 = sampledTrace sixStep hold (cycle6 p 0) k 5 ∧
    sampledTrace sixStep hold (cycle6 p 0) (k+2) 5 = !(sampledTrace sixStep hold (cycle6 p 0) k 5) := by
  simp only [trace6 hold hh, period_cast]
  refine ⟨trivial, ?_⟩
  simpa only [phase_add, phase_one, phase_two] using (outputs6 p (Fin.ofNat 4 k)).1

theorem transient_false (hold : Nat) (hh : 4 ≤ hold) :
    ∃ t : Nat, t < 4 * hold ∧ tickTrace sixStep hold (cycle6 false 0) t 4 ≠ tickTrace sixStep hold (cycle6 false 0) t 2 := by
  refine ⟨1, by omega, ?_⟩
  simp only [tickTrace, Nat.zero_div, Nat.zero_mod, decide_true]
  decide

theorem transient_true (hold : Nat) (hh : 4 ≤ hold) :
    ∃ t : Nat, t < 4 * hold ∧ tickTrace sixStep hold (cycle6 true 0) t 4 ≠ tickTrace sixStep hold (cycle6 true 0) t 2 := by
  have hb : tickTrace sixStep hold (cycle6 true 0) hold = cycle6 true 1 := by
    rw [first_block sixStep hold (cycle6 true 0) hold le_rfl]
    exact settle_after sixStep true _ _ (macro6 true 0).1 (macro6 true 0).2 hold hh
  have hd : hold / hold = 1 := Nat.div_self (by omega)
  refine ⟨hold + 1, by omega, ?_⟩
  simp only [tickTrace, hb, hd]
  decide

end LawsOfForm.CircuitProof
open LawsOfForm

theorem solution (hold : Nat) (hhold : 4 ≤ hold) :
  (∀ (s : Fin 8 → Bool), eightStep false s = s → ∀ k : Nat,
    sampledTrace eightStep hold s (k + 4) 7 = sampledTrace eightStep hold s k 7 ∧
    sampledTrace eightStep hold s (k + 2) 7 = !(sampledTrace eightStep hold s k 7) ∧
    sampledTrace eightStep hold s (k + 1) 7 = sampledTrace eightStep hold s k 3) ∧
  (∀ (s : Fin 6 → Bool), sixStep false s = s → ∀ k : Nat,
    sampledTrace sixStep hold s (k + 4) 5 = sampledTrace sixStep hold s k 5 ∧
    sampledTrace sixStep hold s (k + 2) 5 = !(sampledTrace sixStep hold s k 5)) ∧
  (∃ s : Fin 8 → Bool, eightStep false s = s) ∧
  (∃ s : Fin 6 → Bool, sixStep false s = s) := by
  open LawsOfForm.CircuitProof in
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs k
    rcases fixed8 s hs with rfl | rfl
    · exact division8 hold hhold false k
    · exact division8 hold hhold true k
  · intro s hs k
    rcases fixed6 s hs with rfl | rfl
    · exact division6 hold hhold false k
    · exact division6 hold hhold true k
  · exact ⟨cycle8 false 0, by decide⟩
  · exact ⟨cycle6 false 0, by decide⟩

#print axioms solution
