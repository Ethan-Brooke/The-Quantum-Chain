import GateOrder
import GateSymmetry

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
open LawsOfForm APFPaper5.K1.SideAndRing
open APFOne.GateSymmetry (two exchange partner)
namespace APFOne.ReciprocalPair

abbrev Ring := GateOrder.RingState
abbrev U := GateOrder.refresh
private abbrev K := APFPaper5.K1.SideAndRing.knock

/-- Probe the original NOR equation at blank inputs, raising only the candidate
input. The output falling to false identifies an actual incoming edge. -/
def feeds (i j : Fin 8) : Bool := !(eightStep false (fun k => k == j) i)
def facesDrive (i : Fin 8) : Bool := !(eightStep true (fun _ => false) i)
def innerPair (i : Fin 8) : Bool :=
  (List.finRange 8).any (fun j => i != j && feeds i j && feeds j i) &&
  (List.finRange 8).any (fun j => facesDrive j && feeds i j)

def pickGate (b : Bool) : Fin 8 := if b then 3 else 2

theorem pair_from_wiring : (∀ i, innerPair i = true ↔ i = 2 ∨ i = 3) ∧
    ∀ b, partner (pickGate b) = pickGate (!b) := by decide

/-- After the transient, refresh one gate now and one after the next knock,
then give the ring two ordinary knocks. The two choices are independent. -/
def finishFrom (i j : Fin 8) (t : Ring) := two (U j (K (U i t)))
def prepare (i j : Fin 8) (z : Ring) := finishFrom i j (two z)

private abbrev P := RingBasin.Packed
private abbrev S := RingBasin.step
private def update (i : Fin 8) (v : P) := RingBasin.encode (U i (RingBasin.decode v))
private def finishP (i j : Fin 8) (v : P) := S (S (update j (S (update i v))))
private theorem decode_two (v : P) : RingBasin.decode (S (S v)) = two (RingBasin.decode v) := by
  rw [RingBasin.decode_step,RingBasin.decode_step]; rfl
private theorem bridge (i j : Fin 8) (v : P) :
    RingBasin.decode (finishP i j v) = finishFrom i j (RingBasin.decode v) := by
  simp only [finishP,update,RingBasin.decode_encode,RingBasin.decode_step,finishFrom,two]

private def sample (k : Fin 8) : P :=
  match k.val with
  | 0 => (false,0) | 1 => (false,255) | 2 => (true,0) | 3 => (true,238)
  | 4 => (false,73) | 5 => (false,148) | 6 => (true,100) | _ => (true,138)

private theorem cover (z : Ring) : ∃ k, two z = RingBasin.decode (sample k) := by
  let v := RingBasin.encode z
  let t := S (S v)
  have after := RingBasin.terminal_cases v
  have test : ∀ d : Bool, ∀ w : Fin 256,
      let x : P := (d,BitVec.ofNat 8 w.val)
      (RingBasin.settledCode x || RingBasin.shortCode x) = true → ∃ k, x = sample k := by decide +kernel
  have mem : ∃ k, t = sample k := by
    simpa using test t.1 ⟨t.2.toNat,t.2.isLt⟩ (by simpa using after)
  obtain ⟨k,hk⟩ := mem
  refine ⟨k,?_⟩
  calc
    two z = two (RingBasin.decode v) := congrArg two (RingBasin.decode_encode z).symm
    _ = RingBasin.decode t := (decode_two v).symm
    _ = _ := congrArg RingBasin.decode hk

theorem every_choice_settles (z : Ring) (a b : Bool) :
    held (prepare (pickGate a) (pickGate b) z) := by
  obtain ⟨k,hk⟩ := cover z
  have table : ∀ k : Fin 8, ∀ a b : Bool,
      RingBasin.settledCode (finishP (pickGate a) (pickGate b) (sample k)) = true := by decide +kernel
  have h := (RingBasin.count_test_iff_held _).mp (table k a b)
  rw [bridge] at h
  simpa only [prepare,hk] using h

/-- These are also the only two addresses that work independently in each
slot of this particular history for every starting pattern. -/
theorem universal_slots_iff (i j : Fin 8) :
    (∀ z, held (prepare i j z)) ↔ innerPair i = true ∧ innerPair j = true := by
  have finite : ∀ i j : Fin 8,
      (List.finRange 8).all (fun k => RingBasin.settledCode (finishP i j (S (S (sample k))))) =
      (innerPair i && innerPair j) := by decide +kernel
  constructor
  · intro h
    apply (by decide : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true)
    rw [← finite]
    apply List.all_eq_true.mpr
    intro k _
    apply (RingBasin.count_test_iff_held _).mpr
    rw [bridge,decode_two]
    exact h _
  · rintro ⟨hi,hj⟩ z
    rcases (pair_from_wiring.1 _).mp hi with rfl|rfl <;>
      rcases (pair_from_wiring.1 _).mp hj with rfl|rfl
    · exact every_choice_settles z false false
    · exact every_choice_settles z false true
    · exact every_choice_settles z true false
    · exact every_choice_settles z true true

/-- A previously four-step preparation keeps its native orientation through
the same five knocks. Each extra refresh at the terminal stages is idle. -/
theorem preserves_native_phase (z : Ring) (h : held (two z)) (a b : Bool) :
    prepare (pickGate a) (pickGate b) z = two (K (two z)) := by
  obtain ⟨k,hk⟩ := cover z
  have table : ∀ k : Fin 8, ∀ a b : Bool, RingBasin.settledCode (sample k) = true →
      finishP (pickGate a) (pickGate b) (sample k) = S (S (S (sample k))) := by decide +kernel
  rw [hk] at h
  have eq := congrArg RingBasin.decode (table k a b ((RingBasin.count_test_iff_held _).mpr h))
  rw [bridge,decode_two,RingBasin.decode_step] at eq
  simpa only [prepare,hk] using eq

/-- From a short terminal state the two constant choices produce the two
different exchanged orientations; every mixed choice gives one of them. -/
theorem both_orientations (z : Ring) (h : ¬ held (two z)) :
    let left := prepare 2 2 z
    let right := prepare 3 3 z
    right = exchange left ∧ right ≠ left ∧
    ∀ a b, prepare (pickGate a) (pickGate b) z = left ∨ prepare (pickGate a) (pickGate b) z = right := by
  obtain ⟨k,hk⟩ := cover z
  rw [hk] at h
  have hn : RingBasin.settledCode (sample k) ≠ true := fun t => h ((RingBasin.count_test_iff_held _).mp t)
  have table : ∀ k : Fin 8, RingBasin.settledCode (sample k) ≠ true →
      let f := fun i j => finishP i j (sample k)
      (∀ i : Fin 8, (RingBasin.decode (f 3 3)).2 i = (exchange (RingBasin.decode (f 2 2))).2 i) ∧
      (f 3 3).1 = (f 2 2).1 ∧ (RingBasin.decode (f 3 3)).2 3 ≠ (RingBasin.decode (f 2 2)).2 3 ∧
      ∀ a b, f (pickGate a) (pickGate b) = f 2 2 ∨ f (pickGate a) (pickGate b) = f 3 3 := by decide +kernel
  obtain ⟨partners,drive,diff,choices⟩ := table k hn
  dsimp only
  simp only [prepare,hk,←bridge]
  refine ⟨Prod.ext drive (funext partners),fun eq => diff (congrArg (fun v : Ring => v.2 3) eq),?_⟩
  intro a b
  exact (choices a b).imp (congrArg RingBasin.decode) (congrArg RingBasin.decode)

#print axioms pair_from_wiring
#print axioms every_choice_settles
#print axioms universal_slots_iff
#print axioms preserves_native_phase
#print axioms both_orientations
end APFOne.ReciprocalPair
