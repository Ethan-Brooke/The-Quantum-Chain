import Definitions.Def_APFPaper5_K1_PutBackUpToAChangeThePerturbationsCannotSee
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

open APFPaper5.K1.SideAndRing LawsOfForm
namespace APFOne.RingBasin

abbrev Packed := Bool × BitVec 8

def pack (s : Fin 8 → Bool) : BitVec 8 :=
  .cons (s 7) (.cons (s 6) (.cons (s 5) (.cons (s 4)
    (.cons (s 3) (.cons (s 2) (.cons (s 1) (.ofBool (s 0))))))))

def bits (w : BitVec 8) (i : Fin 8) := w.getLsbD i.val

theorem bits_pack (s : Fin 8 → Bool) : bits (pack s) = s := by
  funext i
  fin_cases i <;> simp only [bits, pack, BitVec.getLsbD_cons] <;> first | rfl | (change (BitVec.ofBool (s 0)).getLsbD 0 = s 0; cases s 0 <;> rfl)

def decode (v : Packed) : St := (v.1, bits v.2)
def encode (z : St) : Packed := (z.1,pack z.2)

theorem decode_encode (z : St) : decode (encode z) = z :=
  Prod.ext rfl (bits_pack z.2)

def gate (a : Bool) (w : BitVec 8) := pack (eightStep a (bits w))

def step (v : Packed) : Packed :=
  let a := !v.1
  let g := gate a
  (a,g (g (g (g v.2))))

theorem decode_step (v : Packed) : decode (step v) = knock (decode v) := by
  refine Prod.ext rfl ?_
  change bits (gate _ (gate _ (gate _ (gate _ v.2)))) = _
  simp only [gate,bits_pack,knock,decode,settle]

def settledCode (v : Packed) : Bool :=
  if v.1 then v.2 == 100 || v.2 == 138 else v.2 == 73 || v.2 == 148

def shortCode (v : Packed) : Bool :=
  v.2 == 0 || v.2 == (if v.1 then 238 else 255)

theorem terminal_cases (v : Packed) :
    let t := step (step v)
    (settledCode t || shortCode t) = true := by
  have all : ∀ a : Bool, (List.range 256).all (fun k =>
      let t := step (step (a,BitVec.ofNat 8 k))
      settledCode t || shortCode t) = true := by decide +kernel
  obtain ⟨a,w⟩ := v
  have h := (List.all_eq_true.mp (all a)) w.toNat (List.mem_range.mpr w.isLt)
  simpa using h


private theorem bits_injective : Function.Injective bits := by
  intro a b e
  exact BitVec.eq_of_getLsbD_eq_iff.mpr (fun k h => congrFun e ⟨k,h⟩)

private theorem decode_injective : Function.Injective decode := by
  intro a b e
  exact Prod.ext (congrArg (fun s : St => s.1) e) (bits_injective (congrArg (fun s : St => s.2) e))

private theorem held_code (v : Packed) : held (decode v) ↔ gate v.1 v.2 = v.2 := by
  change eightStep v.1 (bits v.2) = bits v.2 ↔ _
  rw [← bits_injective.eq_iff (a := gate v.1 v.2) (b := v.2)]
  simp only [gate,bits_pack]

private theorem decode_iterate (n : Nat) (v : Packed) :
    decode (step^[n] v) = knock^[n] (decode v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',decode_step,ih]

private theorem cycle_check (v : Packed) (h : (settledCode v || shortCode v) = true) :
    step^[4] v = v ∧ (step^[2] v ≠ v ↔ gate v.1 v.2 = v.2) := by
  have table : ∀ a : Bool, ∀ k : Fin 256,
      let t : Packed := (a,BitVec.ofNat 8 k.val)
      (settledCode t || shortCode t) = true →
        step^[4] t = t ∧ (step^[2] t ≠ t ↔ gate t.1 t.2 = t.2) := by decide +kernel
  obtain ⟨a,w⟩ := v
  simpa using table a ⟨w.toNat,w.isLt⟩ (by simpa using h)

/-- After the first two actual knocks, every ring is periodic. Its least period is
four exactly when it is then settled; every other ring is back in two.
One knock always reverses the input bit. -/
theorem after_two (z : St) :
    let y := knock (knock z)
    knock^[4] y = y ∧ (knock^[2] y ≠ y ↔ held y) ∧ knock y ≠ y := by
  let t := step (step (encode z))
  have here : decode t = knock (knock z) := by rw [show t = step (step (encode z)) from rfl,
    decode_step,decode_step,decode_encode]
  have cyc := cycle_check t (terminal_cases (encode z))
  dsimp only
  rw [← here,← decode_iterate,← decode_iterate]
  simp only [ne_eq,decode_injective.eq_iff,held_code]
  refine ⟨cyc.1,cyc.2,?_⟩
  intro fixed
  have bit := congrArg Prod.fst fixed
  change (!t.1) = t.1 at bit
  exact (by decide : ∀ b : Bool, (!b) ≠ b) t.1 bit

theorem count_test_iff_held (v : Packed) :
    settledCode v = true ↔ held (decode v) := by
  rw [held_code]
  have checked : ∀ a : Bool, ∀ k : Fin 256,
      let w := BitVec.ofNat 8 k.val
      settledCode (a,w) = true ↔ gate a w = w := by decide +kernel
  obtain ⟨a,w⟩ := v
  simpa using checked a ⟨w.toNat,w.isLt⟩

def quarterStarts (drive : Bool) : Nat :=
  ((List.range 256).filter (fun k => settledCode (step (step (drive,BitVec.ofNat 8 k))))).length

theorem start_counts : quarterStarts false = 96 ∧ quarterStarts true = 110 := by decide +kernel

#print axioms after_two
#print axioms start_counts


/-- Sample the original two output gates at the first blank drive at or after
this reading. The drive alternates under each knock. -/
def opposedAtBlank (y : St) : Prop :=
  let sample := if y.1 then knock y else y
  sample.2 3 ≠ sample.2 7

private def opposedCode (v : Packed) : Prop :=
  let w := (if v.1 then step v else v).2
  w.getLsbD 3 ≠ w.getLsbD 7

private theorem opposed_decode (v : Packed) : opposedAtBlank (decode v) ↔ opposedCode v := by
  rcases v with ⟨a,w⟩
  cases a
  · rfl
  · change (knock (decode (true,w))).2 3 ≠ (knock (decode (true,w))).2 7 ↔ _
    rw [← decode_step]
    rfl

/-- At the eventual cycle a single blank-drive observation at gates 3 and 7
decides the period. The shorter cycles have equal outputs there. -/
theorem held_iff_opposed_at_blank (z : St) :
    let y := knock (knock z)
    held y ↔ opposedAtBlank y := by
  let t := step (step (encode z))
  have here : decode t = knock (knock z) := by
    rw [show t = step (step (encode z)) from rfl,decode_step,decode_step,decode_encode]
  dsimp only
  rw [← here,opposed_decode,← count_test_iff_held]
  have table : ∀ a : Bool, ∀ k : Fin 256,
      let v : Packed := (a,BitVec.ofNat 8 k.val)
      (settledCode v || shortCode v) = true → (settledCode v = true ↔ opposedCode v) := by
    unfold opposedCode
    decide +kernel
  obtain e := terminal_cases (encode z)
  change (settledCode t || shortCode t) = true at e
  simpa using table t.1 ⟨t.2.toNat,t.2.isLt⟩ (by simpa using e)

#print axioms held_iff_opposed_at_blank

end APFOne.RingBasin
