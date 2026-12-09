import Derive1328.SameIsAComplexMultiple
import Definitions.Def_APFOne_TheBridgeAtNoughtLinksOnTheOneWorldItsStepsTheTickTheCommonKnockAndTheOccupantsKnockAtAPointItsMeasurementsEffectsMixturesReadingsAndMatrices

set_option autoImplicit false
open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links
open Complex (I)
open APFOne.BridgeAtNought (Step run cpart reading)

namespace APFSib.SameAtNoughtLinks

/-- A field read as two complex numbers at each place. -/
def Z (ψ : V3 → Num4) : V3 → ℂ × ℂ := fun p => (cpart true (ψ p), cpart false (ψ p))

/-- The steps of row 486 read on the two complex numbers. -/
def cstep : Step → (V3 → ℂ × ℂ) → V3 → ℂ × ℂ
  | .tick k, F => fun p => ((F (behind k p)).1 + I * (F (behind k p)).2, (F (ahead k p)).1 - I * (F (ahead k p)).2)
  | .knock, F => fun p => (I * (F p).1, I * (F p).2)
  | .knockAt q, F => fun p => if p.x = q.x ∧ p.y = q.y ∧ p.z = q.z then (I * (F p).1, I * (F p).2) else F p

/-- The run on the two complex numbers. -/
def crun : List Step → (V3 → ℂ × ℂ) → V3 → ℂ × ℂ
  | [], F => F
  | s :: l, F => crun l (cstep s F)

theorem cpart_ext (w : Num4) : cpart true w = (w.r : ℂ) + (w.x : ℂ) * I ∧ cpart false w = (w.y : ℂ) + (w.z : ℂ) * I := by
  constructor <;> apply Complex.ext <;> simp [cpart]

theorem ct (w : Num4) : cpart true w = (w.r : ℂ) + (w.x : ℂ) * I := (cpart_ext w).1
theorem cf (w : Num4) : cpart false w = (w.y : ℂ) + (w.z : ℂ) * I := (cpart_ext w).2

theorem Z_iTurn (w : Num4) : (cpart true (iTurn w), cpart false (iTurn w)) = (I * cpart true w, I * cpart false w) := by
  simp only [Prod.mk.injEq, ct, cf, iTurn, turnInPlace, qmul]
  push_cast
  constructor <;> (ring_nf; simp only [Complex.I_sq]; ring)

theorem Z_step (s : Step) (ψ : V3 → Num4) : Z (run [s] ψ) = cstep s (Z ψ) := by
  funext p
  cases s with
  | tick k =>
    simp only [run, Z, cstep, tickField, Prod.mk.injEq, ct, cf, APFPaper6.MarkWorld.relay]
    push_cast
    constructor <;> (ring_nf; simp only [Complex.I_sq]; ring)
  | knock =>
    simp only [run, Z, cstep]
    exact Z_iTurn (ψ p)
  | knockAt q =>
    simp only [run, Z, cstep, APFOne.BridgeAtNought.knockAt]
    split_ifs
    · exact Z_iTurn (ψ p)
    · rfl

theorem run_cons (s : Step) (l : List Step) (ψ : V3 → Num4) : run (s :: l) ψ = run l (run [s] ψ) := by
  cases s <;> rfl

theorem Z_run (l : List Step) (ψ : V3 → Num4) : Z (run l ψ) = crun l (Z ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons s l ih => rw [run_cons, ih, Z_step]; rfl

/-- Two fields of pairs combined with complex coefficients. -/
def lin (U V : ℂ) (F G : V3 → ℂ × ℂ) : V3 → ℂ × ℂ := fun p =>
  (U * (F p).1 + V * (G p).1, U * (F p).2 + V * (G p).2)

theorem cstep_lin (s : Step) (U V : ℂ) (F G : V3 → ℂ × ℂ) :
    cstep s (lin U V F G) = lin U V (cstep s F) (cstep s G) := by
  funext p
  cases s with
  | tick k => simp only [cstep, lin, Prod.mk.injEq]; constructor <;> ring
  | knock => simp only [cstep, lin, Prod.mk.injEq]; constructor <;> ring
  | knockAt q =>
    simp only [cstep, lin]
    split_ifs
    · simp only [Prod.mk.injEq]; constructor <;> ring
    · rfl

theorem crun_lin (l : List Step) (U V : ℂ) (F G : V3 → ℂ × ℂ) :
    crun l (lin U V F G) = lin U V (crun l F) (crun l G) := by
  induction l generalizing F G with
  | nil => rfl
  | cons s l ih => simp only [crun]; rw [cstep_lin, ih]

theorem Z_onlyAt (c : V3) (v : Num4) :
    Z (onlyAt c v) = lin (cpart true v) (cpart false v) (Z (onlyAt c APFOne.BridgeAtNought.e1))
      (Z (onlyAt c APFOne.BridgeAtNought.e2)) := by
  funext p
  by_cases h : p = c
  · subst h; simp [Z, lin, onlyAt, ct, cf, APFOne.BridgeAtNought.e1, APFOne.BridgeAtNought.e2]
  · simp [Z, lin, onlyAt, h, ct, cf]

/-- 1. **The bridge at nought links is complex-linear.** What any list leaves at a place, on either side, from a
number held at one place, is that number's two complex parts times the row read from the two unit numbers. -/
theorem what_a_list_leaves_is_the_numbers_parts_times_the_row (l : List Step) (c q : V3) (v : Num4) :
    (Z (run l (onlyAt c v)) q).1 = cpart true v * (Z (run l (onlyAt c APFOne.BridgeAtNought.e1)) q).1 +
        cpart false v * (Z (run l (onlyAt c APFOne.BridgeAtNought.e2)) q).1 ∧
    (Z (run l (onlyAt c v)) q).2 = cpart true v * (Z (run l (onlyAt c APFOne.BridgeAtNought.e1)) q).2 +
        cpart false v * (Z (run l (onlyAt c APFOne.BridgeAtNought.e2)) q).2 := by
  rw [Z_run, Z_run, Z_run, Z_onlyAt, crun_lin]
  exact ⟨rfl, rfl⟩

open APFOne.BridgeAtNought (e1 e2 reach ticks Eff Out)

def o0 : V3 := ⟨0, 0, 0⟩
def lTick : List Step := [.tick 0]
def lHeld : List Step := [.tick 1, .tick 2, .tick 0, .knockAt ⟨-1, -1, -1⟩, .tick 1, .tick 2, .tick 0]

theorem tick_e1 : run lTick (onlyAt o0 e1) ⟨1, 0, 0⟩ = ⟨1, 0, 0, 0⟩ := by decide
theorem tick_e2 : run lTick (onlyAt o0 e2) ⟨1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ := by decide
theorem held_e1 : run lHeld (onlyAt o0 e1) o0 = ⟨1, -3, 0, 0⟩ := by decide
theorem held_e2 : run lHeld (onlyAt o0 e2) o0 = ⟨1, -1, 0, -4⟩ := by decide

theorem mem_tick : (⟨1, 0, 0⟩ : V3) ∈ reach {o0} lTick := by decide
theorem mem_held : o0 ∈ reach {o0} lHeld := by decide
theorem mem_nil : o0 ∈ reach {o0} [] := by decide

/-- A number not nought, held alone, as a state of row 486's bridge. -/
def pure0 (v : Num4) (hv : weight v ≠ 0) : APFOne.BridgeAtNought.Mix :=
  ⟨1, ⟨fun _ => ((1 : ℚ), v), ⟨fun _ => ⟨by norm_num, hv⟩, by simp⟩⟩⟩

theorem ww_single (p : V3) (v : Num4) (hv : weight v ≠ 0) (l : List Step) (o : Out p l) :
    APFOne.BridgeAtNought.worldWeight p (pure0 v hv) ⟨l, {o}⟩ =
      (reading l p o.1.1 o.2 v : ℝ) / ((2 : ℝ) ^ ticks l * (weight v : ℝ)) := by
  show ∑ _k : Fin 1, (((1 : ℚ) : ℝ)) * ((∑ o' ∈ ({o} : Finset (Out p l)),
    (reading l p o'.1.1 o'.2 v : ℝ)) / ((2 : ℝ) ^ ticks l * (weight v : ℝ))) = _
  simp

/-- From one effect of a single outcome weighing two numbers alike: their readings, crossed with their
weights, are equal. -/
theorem crossed (p : V3) (v w : Num4) (hv : weight v ≠ 0) (hw : weight w ≠ 0) (l : List Step) (o : Out p l)
    (h : APFOne.BridgeAtNought.worldWeight p (pure0 v hv) ⟨l, {o}⟩ =
      APFOne.BridgeAtNought.worldWeight p (pure0 w hw) ⟨l, {o}⟩) :
    (reading l p o.1.1 o.2 v : ℝ) * (weight w : ℝ) = (reading l p o.1.1 o.2 w : ℝ) * (weight v : ℝ) := by
  rw [ww_single, ww_single] at h
  have h2 : (0 : ℝ) < 2 ^ ticks l := by positivity
  have hv' : (weight v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hw' : (weight w : ℝ) ≠ 0 := by exact_mod_cast hw
  field_simp at h
  linear_combination h

theorem read_nil_true (v : Num4) : reading [] o0 o0 true v = v.r * v.r + v.x * v.x := by
  simp [reading, run, onlyAt, APFPaper6.MarkWorld.partOn, weight]; ring

theorem read_nil_false (v : Num4) : reading [] o0 o0 false v = v.y * v.y + v.z * v.z := by
  simp [reading, run, onlyAt, APFPaper6.MarkWorld.partOn, weight]; ring

theorem read_tick (v : Num4) :
    reading lTick o0 ⟨1, 0, 0⟩ true v = (v.r - v.z) * (v.r - v.z) + (v.x + v.y) * (v.x + v.y) := by
  simp [reading, lTick, run, tickField, onlyAt, behind, ahead, o0, APFPaper6.MarkWorld.partOn, weight,
    APFPaper6.MarkWorld.relay]; ring

theorem read_held (v : Num4) :
    (reading lHeld o0 o0 true v : ℝ) =
      ((v.r + 3 * v.x + v.y + v.z : ℤ) : ℝ) ^ 2 + ((v.x - 3 * v.r + v.z - v.y : ℤ) : ℝ) ^ 2 := by
  have hl := (what_a_list_leaves_is_the_numbers_parts_times_the_row lHeld o0 o0 v).1
  simp only [Z] at hl
  rw [held_e1, held_e2] at hl
  have hre := congrArg Complex.re hl
  have him := congrArg Complex.im hl
  rw [ct, ct, ct, ct, cf] at hre him
  simp at hre him
  simp only [reading, APFPaper6.MarkWorld.partOn, weight]
  push_cast
  rw [hre, him]
  ring

open APFSib.CarryingAndTheKnock (toC cm)

/-- 2. **At nought links, with the occupant's knock at a point among the steps, two numbers not nought that
every effect of row 486's bridge weighs alike are complex multiples.** Four effects of a single outcome do it:
nothing read on each side at the origin, one tick read ahead, and six ticks with the knock at (−1, −1, −1). -/
theorem at_nought_links_with_the_occupants_knock_two_numbers_every_effect_weighs_alike_are_complex_multiples
    (v w : Num4) (hv : weight v ≠ 0) (hw : weight w ≠ 0)
    (h : ∀ x : Eff o0, APFOne.BridgeAtNought.worldWeight o0 (pure0 v hv) x =
      APFOne.BridgeAtNought.worldWeight o0 (pure0 w hw) x) :
    ∃ c : ℂ, toC v = cm c (toC w) := by
  have e0t := crossed o0 v w hv hw [] (⟨o0, mem_nil⟩, true) (h _)
  have e0f := crossed o0 v w hv hw [] (⟨o0, mem_nil⟩, false) (h _)
  have et := crossed o0 v w hv hw lTick (⟨⟨1, 0, 0⟩, mem_tick⟩, true) (h _)
  have eh := crossed o0 v w hv hw lHeld (⟨o0, mem_held⟩, true) (h _)
  dsimp only at e0t e0f et eh
  rw [read_nil_true, read_nil_true] at e0t
  rw [read_nil_false, read_nil_false] at e0f
  rw [read_tick, read_tick] at et
  rw [read_held, read_held] at eh
  push_cast at e0t e0f et eh
  have hwa : ((weight w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hw
  have hwb : ((weight v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hv
  have hb : ![(toC w).1, (toC w).2] ≠ 0 := by
    intro h0
    apply hw
    have a := congrFun h0 0
    have b := congrFun h0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, toC] at a b
    have a1 := congrArg Complex.re a; have a2 := congrArg Complex.im a
    have b1 := congrArg Complex.re b; have b2 := congrArg Complex.im b
    simp at a1 a2 b1 b2
    simp [weight, a1, a2, b1, b2]
  obtain ⟨c, hc⟩ := APFSib.SameIsAComplexMultiple.equal_scaled_kets_are_complex_multiples
    ![(toC v).1, (toC v).2] ![(toC w).1, (toC w).2] _ _ hwa hwb hb (fun i j => by
      fin_cases i <;> fin_cases j <;>
        apply Complex.ext <;>
          simp [toC, Complex.mul_re, Complex.mul_im]
      · linear_combination e0t
      · ring
      · linear_combination (1 / 8 : ℝ) * eh - e0t - (1 / 4 : ℝ) * et
      · linear_combination (1 / 2 : ℝ) * et - (1 / 2 : ℝ) * e0t - (1 / 2 : ℝ) * e0f
      · linear_combination (1 / 8 : ℝ) * eh - e0t - (1 / 4 : ℝ) * et
      · linear_combination -(1 / 2 : ℝ) * et + (1 / 2 : ℝ) * e0t + (1 / 2 : ℝ) * e0f
      · linear_combination e0f
      · ring)
  refine ⟨c, ?_⟩
  have h0 := hc 0
  have h1 := hc 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp only [cm]
  exact Prod.ext h0 h1

/-- 3. **Item 3 inside the 39.** Let `Same` be "no continuation tells apart". If the weight is among the readings,
and so are row 486's effects at the origin (the grid's ticks, the common knock and the occupant's knock at a point,
read by the weight of a side), then the same differ by a complex multiple, nought included. No links are used. -/
theorem at_nought_links_with_the_occupants_knock_the_same_differ_by_a_complex_multiple (Same : Num4 → Num4 → Prop)
    (hweight : ∀ a b, Same a b → weight a = weight b)
    (heff : ∀ a b (ha : weight a ≠ 0) (hb : weight b ≠ 0), Same a b →
      ∀ x : Eff o0, APFOne.BridgeAtNought.worldWeight o0 (pure0 a ha) x =
        APFOne.BridgeAtNought.worldWeight o0 (pure0 b hb) x) :
    ∀ a b, Same a b → ∃ c : ℂ, toC a = cm c (toC b) := by
  intro a b hab
  by_cases hb : weight b = 0
  · have ha : weight a = 0 := by rw [hweight a b hab, hb]
    refine ⟨0, ?_⟩
    rw [APFSib.SameIsAComplexMultiple.weight_eq_zero a ha, APFSib.SameIsAComplexMultiple.weight_eq_zero b hb]
    simp [toC, cm]
  · have ha : weight a ≠ 0 := by rw [hweight a b hab]; exact hb
    exact at_nought_links_with_the_occupants_knock_two_numbers_every_effect_weighs_alike_are_complex_multiples
      a b ha hb (heff a b ha hb hab)

/-- 4. **MSG 233's theorem with item 3 met inside the 39:** a carrying of B01's objects that adds, with two
complex-independent numbers, goes with the knock or its reverse, where "same" is read through the weight and row
486's effects at nought links. -/
theorem at_nought_links_a_carrying_of_B01s_objects_that_adds_goes_with_the_quarter_turn_up_to_the_hand
    (Same : Num4 → Num4 → Prop) (C : Num4 → Num4)
    (hknock : ∀ q, Same (iTurn q) q) (hcarry : ∀ a b, Same a b → Same (C a) (C b))
    (hweight : ∀ a b, Same a b → weight a = weight b)
    (heff : ∀ a b (ha : weight a ≠ 0) (hb : weight b ≠ 0), Same a b →
      ∀ x : Eff o0, APFOne.BridgeAtNought.worldWeight o0 (pure0 a ha) x =
        APFOne.BridgeAtNought.worldWeight o0 (pure0 b hb) x)
    (hadd : ∀ a b, C (APFSib.CarryingAndTheKnock.add4 a b) =
      APFSib.CarryingAndTheKnock.add4 (C a) (C b))
    (hspan : ∃ q1 q2, APFSib.CarryingAndTheKnock.det2 (toC (C q1)) (toC (C q2)) ≠ 0) :
    (∀ q, C (iTurn q) = iTurn (C q)) ∨ (∀ q, C (iTurn q) = iTurn (iTurn (iTurn (C q)))) :=
  APFSib.CarryingAndTheKnock.a_carrying_of_B01s_objects_that_adds_goes_with_the_quarter_turn_up_to_the_hand
    Same C hknock hcarry (at_nought_links_with_the_occupants_knock_the_same_differ_by_a_complex_multiple Same
      hweight heff) hadd hspan

end APFSib.SameAtNoughtLinks
