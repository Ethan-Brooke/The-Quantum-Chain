import ReadDelay

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
open LawsOfForm APFPaper5.K1.SideAndRing
namespace APFOne.GateOrder

abbrev RingState := APFPaper5.K1.SideAndRing.St

/-- Keep the drive fixed and let one gate read its existing two NOR inputs. -/
def refresh (i : Fin 8) (z : RingState) : RingState :=
  (z.1,fun j => if j = i then eightStep z.1 z.2 j else z.2 j)

def run : List (Fin 8) → RingState → RingState
  | [],z => z
  | i::t,z => run t (refresh i z)

def settlingOrder : List (Fin 8) := [0,1,6,4,3,2,5,7]
def cyclingOrder : List (Fin 8) := [0,2,7,5,3,4,6,1]

theorem same_gates : settlingOrder.Perm cyclingOrder ∧
    settlingOrder.Nodup ∧ ∀ i : Fin 8, i ∈ settlingOrder := by decide

private def packedGate (i : Fin 8) (v : RingBasin.Packed) : RingBasin.Packed :=
  let mask : BitVec 8 := 1 <<< i.val
  let update := eightStep v.1 (RingBasin.bits v.2) i
  (v.1,if update then v.2 ||| mask else v.2 &&& ~~~mask)

private theorem decode_gate (i : Fin 8) (v : RingBasin.Packed) :
    RingBasin.decode (packedGate i v) = refresh i (RingBasin.decode v) := by
  have correct : ∀ a : Bool, ∀ k : Fin 256, ∀ i j : Fin 8,
      let w := (a,BitVec.ofNat 8 k.val)
      (RingBasin.decode (packedGate i w)).2 j = (refresh i (RingBasin.decode w)).2 j := by decide +kernel
  obtain ⟨a,w⟩ := v
  exact Prod.ext rfl (funext fun j => by simpa using correct a ⟨w.toNat,w.isLt⟩ i j)

private def packedRun : List (Fin 8) → RingBasin.Packed → RingBasin.Packed
  | [],v => v
  | i::t,v => packedRun t (packedGate i v)

private theorem decode_run (order : List (Fin 8)) (v : RingBasin.Packed) :
    RingBasin.decode (packedRun order v) = run order (RingBasin.decode v) := by
  induction order generalizing v with
  | nil => rfl
  | cons i t ih => exact (ih _).trans (congrArg (run t) (decode_gate i v))

/-- Two sweeps of this single, fixed, data-independent order settle every
eight-gate preparation, for either unchanged drive. -/
theorem two_sweeps_settle (z : RingState) : held (run (settlingOrder ++ settlingOrder) z) := by
  have table : ∀ d : Bool, (List.range 256).all (fun k =>
    RingBasin.settledCode (packedRun (settlingOrder ++ settlingOrder) (d,BitVec.ofNat 8 k))) = true := by
    decide +kernel
  let v := RingBasin.encode z
  have h := (List.all_eq_true.mp (table v.1)) v.2.toNat (List.mem_range.mpr v.2.isLt)
  have ok : RingBasin.settledCode (packedRun (settlingOrder ++ settlingOrder) v) = true := by simpa using h
  have fixed := (RingBasin.count_test_iff_held _).mp ok
  rw [decode_run,RingBasin.decode_encode] at fixed
  exact fixed

/-- A second permutation of the very same eight gates cycles from blank
at fixed blank drive. Each gate is visited once per sweep in both orders. -/
theorem cycling_from_blank :
    let mask (n : Nat) := RingBasin.decode (false,BitVec.ofNat 8 n)
    run cyclingOrder (mask 0) = mask 185 ∧
    run cyclingOrder (mask 185) = mask 82 ∧
    run cyclingOrder (mask 82) = mask 1 ∧
    run cyclingOrder (mask 1) = mask 185 ∧
    ¬ held (knock (knock (mask 185))) := by
  dsimp only
  have go (m n : Nat) (h : packedRun cyclingOrder (false,BitVec.ofNat 8 m) = (false,BitVec.ofNat 8 n)) :=
    (decode_run cyclingOrder (false,BitVec.ofNat 8 m)).symm.trans (congrArg RingBasin.decode h)
  refine ⟨go 0 185 (by decide),go 185 82 (by decide),go 82 1 (by decide),go 1 185 (by decide),?_⟩
  intro hold
  exact Bool.noConfusion (show false = true from congrFun hold (3 : Fin 8))

theorem good_from_blank :
    run settlingOrder (RingBasin.decode (false,0)) = RingBasin.decode (false,73) := by
  exact (decode_run settlingOrder (false,0)).symm.trans (congrArg RingBasin.decode
    (by decide : packedRun settlingOrder (false,0) = (false,73)))

#print axioms good_from_blank
#print axioms same_gates
#print axioms two_sweeps_settle
#print axioms cycling_from_blank
end APFOne.GateOrder
