import ReciprocalPair

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
open LawsOfForm APFPaper5.K1.SideAndRing APFOne.ReciprocalPair
open APFOne.GateSymmetry (two)
namespace APFOne.SingleResponse

private abbrev K := APFPaper5.K1.SideAndRing.knock
private instance (z : Ring) : Decidable (held z) := by unfold held; infer_instance

/-- The native update of neither, either, or both reciprocal gates, sampled at once. -/
def pulse (left right : Bool) (t : Ring) : Ring :=
  (t.1, fun i => if (i == 2 && left) || (i == 3 && right)
    then eightStep t.1 t.2 i else t.2 i)

def opposed (t : Ring) : Prop := t.2 2 ≠ t.2 3

/-- A gate is eligible when its own existing NOR equation asks it to change. -/
def enabled (i : Fin 8) (t : Ring) : Prop := eightStep t.1 t.2 i ≠ t.2 i

/-- Native value-level operation realized by a gate-local guard. -/
def guarded (i : Fin 8) (t : Ring) := if t.1 = t.2 i then U i t else t

/-- Permit the two encounters at adjacent drive phases; a guarded visit can be idle. -/
def scheduled (i j : Fin 8) (t : Ring) := two (guarded j (K (guarded i t)))

private def rows : List RingBasin.Packed :=
  [(false,0),(false,255),(true,0),(true,238),(false,73),(false,148),(true,100),(true,138)]

private theorem terminal (z : Ring) : ∃ v ∈ rows, RingBasin.decode v = two z := by
  let v := RingBasin.step (RingBasin.step (RingBasin.encode z))
  have tab : ∀ d : Bool, ∀ k : Fin 256, let t : RingBasin.Packed := (d,BitVec.ofNat 8 k.val)
    (RingBasin.settledCode t || RingBasin.shortCode t) = true → t ∈ rows := by decide +kernel
  have mem := tab v.1 ⟨v.2.toNat,v.2.isLt⟩ (by simpa using RingBasin.terminal_cases (RingBasin.encode z))
  exact ⟨v,by simpa using mem,by simp only [v,two,RingBasin.decode_step,RingBasin.decode_encode]⟩

private abbrev P := RingBasin.Packed
private abbrev S := RingBasin.step
private abbrev D := RingBasin.decode
private abbrev H := RingBasin.settledCode

private def packedPulse (a b : Bool) (v : P) := RingBasin.encode (pulse a b (D v))
private def packedGuard (i : Fin 8) (v : P) := RingBasin.encode (guarded i (D v))
private theorem decodePulse (a b : Bool) (v : P) : D (packedPulse a b v) = pulse a b (D v) :=
  RingBasin.decode_encode _
private theorem decodeGuard (i : Fin 8) (v : P) : D (packedGuard i v) = guarded i (D v) :=
  RingBasin.decode_encode _

private theorem encode_decode (v : P) : RingBasin.encode (D v) = v := by
  have table : ∀ a : Bool, ∀ k : Fin 256, let t : P := (a,BitVec.ofNat 8 k.val)
    RingBasin.encode (D t) = t := by decide +kernel
  simpa using table v.1 ⟨v.2.toNat,v.2.isLt⟩
private theorem deq (v w : P) : D v = D w ↔ v = w :=
  ⟨fun h => (encode_decode v).symm.trans ((congrArg RingBasin.encode h).trans (encode_decode w)),congrArg D⟩

private instance (t : Ring) : Decidable (opposed t) := by unfold opposed; infer_instance
private instance (i : Fin 8) (t : Ring) : Decidable (enabled i t) := by unfold enabled; infer_instance

private abbrev terminalTest (v : P) (a b : Bool) :=
  let t := D v
  let u := packedPulse a b v
  (H (S (S u)) = true ↔ H v = true ∨ (a ≠ b ∧ t.1 = t.2 2)) ∧
  (¬H v = true → t.2 2 = t.2 3 ∧ enabled 2 t ∧ enabled 3 t ∧
    (D (S v)).2 2 = t.2 2 ∧ (D (S v)).2 3 = t.2 3 ∧
    (opposed (D u) ↔ a ≠ b))

/-- A short state always has two eligible gates. Splitting them creates immediate
opposition on either drive. That change survives exactly on the matching drive. -/
theorem response_law (z : Ring) (a b : Bool) :
    let t := two z
    (held (two (pulse a b t)) ↔ held t ∨ (a ≠ b ∧ t.1 = t.2 2)) ∧
    (¬held t → t.2 2 = t.2 3 ∧ enabled 2 t ∧ enabled 3 t ∧
      (K t).2 2 = t.2 2 ∧ (K t).2 3 = t.2 3 ∧
      (opposed (pulse a b t) ↔ a ≠ b)) := by
  have table : rows.all (fun v => [false,true].all (fun a => [false,true].all
      (fun b => decide (terminalTest v a b)))) = true := by
    unfold terminalTest opposed enabled
    decide +kernel
  obtain ⟨v,mem,eq⟩ := terminal z
  have val := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table v mem) a
    (by cases a <;> simp)) b (by cases b <;> simp)
  have res : terminalTest v a b := of_decide_eq_true val
  simpa only [terminalTest,RingBasin.count_test_iff_held,RingBasin.decode_step,decodePulse,eq,two] using res

private abbrev scheduleTest (v : P) (a b : Bool) :=
  let i := pickGate a
  let j := pickGate b
  let first := packedGuard i v
  let next := S first
  let second := packedGuard j next
  H (S (S second)) = true ∧
  (H v = true → first = v ∧ second = next ∧ S (S second) = S (S (S v))) ∧
  (¬H v = true →
    (first ≠ v ↔ (D v).1 = (D v).2 2) ∧ (second ≠ next ↔ (D v).1 ≠ (D v).2 2))

/-- With either member chosen independently at each encounter, exactly one local
value changes from any short terminal preparation and none from a settled one. -/
theorem one_effective_update (z : Ring) (a b : Bool) :
    let t := two z
    let i := pickGate a
    let j := pickGate b
    let first := guarded i t
    let next := K first
    let second := guarded j next
    held (scheduled i j t) ∧
    (held t → first = t ∧ second = next ∧ scheduled i j t = two (K t)) ∧
    (¬held t → (first ≠ t ↔ t.1 = t.2 2) ∧ (second ≠ next ↔ t.1 ≠ t.2 2)) := by
  have table : rows.all (fun v => [false,true].all (fun a => [false,true].all
      (fun b => decide (scheduleTest v a b)))) = true := by decide +kernel
  obtain ⟨v,mem,eq⟩ := terminal z
  have val := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp table v mem) a
    (by cases a <;> simp)) b (by cases b <;> simp)
  have res : scheduleTest v a b := of_decide_eq_true val
  dsimp only [scheduleTest] at res
  -- Transport packed equality through decode before projecting native gates.
  rw [←deq (packedGuard (pickGate a) v) v,
      ←deq (packedGuard (pickGate b) _) (S (packedGuard (pickGate a) v)),
      ←deq (S (S (packedGuard (pickGate b) _))) (S (S (S v)))] at res
  simp only [ne_eq,←deq (packedGuard (pickGate a) v) v,
      ←deq (packedGuard (pickGate b) _) (S (packedGuard (pickGate a) v))] at res
  simpa only [RingBasin.count_test_iff_held,RingBasin.decode_step,decodeGuard,eq,two,scheduled] using res

#print axioms response_law
#print axioms one_effective_update
end APFOne.SingleResponse
