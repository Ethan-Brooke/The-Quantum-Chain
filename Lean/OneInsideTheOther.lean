/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OwnMoments

/-!
# Operations in succession: one after the other adds, one inside the other multiplies

Can a gate be used on an input that was prepared by something else, and then a second gate, made apart from the first, on what comes of it, without making a new run for the whole?

A device is a list of settings, and each setting is a run of steps and exchanges. A source is one, and so is a gate. `mat` is what its settings add up to.

1. If a run has come home, whatever is done after it adds to it. What it hands on is one configuration, and not what it came to (`one_after_another`, `one_reading_is_handed_on`).
2. If the later device goes through all its settings on every arrival of the earlier one, what they come to multiplies. Each device is given beforehand, by itself. Every strip is counted at its own moments only, those of the going and the coming too (`one_inside_the_other`).
3. A record of a group in between is a device with two settings. What comes after it is what comes from the moments of that group (`gates_in_a_row`).
4. The price: the arrivals multiply (`the_price`).
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val Step)
local notation "𝔾" => GaussianInt
variable [Movers] {n : ℕ}

/-! ## 1. One after the other -/

/-- **One after the other adds.** -/
theorem one_after_another {u : Run n} (h : mat1 u = 1) (w : Run n) (v : Fin n → ℂ) : own (u ++ w) v = own u v + own w v := by
  rw [own_two, home h]

/-- **What is handed on is one reading.** What a later run does, and what it adds, depends on the earlier one only by where the strips stand at its end. What the earlier one came to is not in it -/
theorem one_reading_is_handed_on {u u' : Run n} {x : Reading n} (h : run u x = run u' x) (w : Run n) :
    run (u ++ w) x = run (u' ++ w) x ∧ own (u ++ w) (vec x) - own u (vec x) = own (u' ++ w) (vec x) - own u' (vec x) := by
  refine ⟨by rw [run_append, run_append, h], ?_⟩
  rw [own_two, own_two, add_sub_cancel_left, add_sub_cancel_left, go_is, go_is, ← vec_run, ← vec_run, h]

/-! ## 2. One inside the other -/

/-- a run that takes one operation back -/
noncomputable def undo (s : Step n (Movers.many n)) : Run n := (run_back [s]).choose
/-- the way back: each operation is taken back, the last one first -/
noncomputable def way_home (p : Run n) : Run n := p.reverse.flatMap undo
/-- **each device takes back its own**, the last one first -/
theorem back_two (u v : Run n) : way_home (u ++ v) = way_home v ++ way_home u := by simp [way_home]
theorem back_is (p : Run n) : mat1 (way_home p) * mat1 p = 1 := by
  induction p with
  | nil => simp [way_home, mat1]
  | cons s u ih =>
    have e : mat1 (undo s) * mat1 [s] = 1 := (run_back [s]).choose_spec
    have o : way_home (s :: u) = way_home u ++ undo s := by simp [way_home]
    rw [o, show s :: u = [s] ++ u from rfl, mat1_two, mat1_two, Matrix.mul_assoc, ← Matrix.mul_assoc (mat1 (way_home u)), ih, one_mul, e]
/-- half a round of every strip -/
noncomputable def half_way_there : Run n := (half (n := n)).choose
theorem halfway_is : mat1 (half_way_there : Run n) = -1 := (half (n := n)).choose_spec

/-- a look: a round that counts what stands there `c` times, and leaves it as it was -/
def Looks (look : Run n) (c : ℂ) : Prop := mat1 look = 1 ∧ ∀ v, own look v = c • v

/-- with two strips or more, each two of which can be exchanged, there is a look -/
theorem there_is_a_look (hn : 2 ≤ n) (ex : ∀ a b : Fin n, a ≠ b → ∃ c, Movers.mv n c = Equiv.swap a b) : ∃ look : Run n, Looks look (2 + 2 * I) := by
  obtain ⟨w, h, e⟩ := one_occupant_own hn ex 1
  refine ⟨w, h, fun v => ?_⟩
  have one : cx (1 : Matrix (Fin n) (Fin n) 𝔾) = 1 := by
    ext a b; by_cases q : a = b
    · subst q; simp [cx]
    · simp [cx, q]
  rw [e, one, one_mulVec]

/-- **one arrival:** go there, look, go back; then half a round, there and back with no look, and half a round again -/
noncomputable def arrival (look p : Run n) : Run n := (p ++ (look ++ way_home p)) ++ (half_way_there ++ ((p ++ way_home p) ++ half_way_there))

/-- one arrival, there with a look and back, brings every strip home -/
theorem arrival_home {look : Run n} {c : ℂ} (hl : Looks look c) (p : Run n) : mat1 (arrival look p) = 1 := by
  simp only [arrival, mat1_two, hl.1, back_is, halfway_is, mul_one, mul_neg, neg_neg]

/-- the going and the coming count for nothing. What is left is what stood there -/
theorem arrival_counts {look : Run n} {c : ℂ} (hl : Looks look c) (p : Run n) (v : Fin n → ℂ) : own (arrival look p) v = c • (mat1 p *ᵥ v) := by
  have pb : ∀ v, go (way_home p) (go p v) = v := fun v => by rw [go_is, go_is, mulVec_mulVec, back_is, one_mulVec]
  have hw : ∀ v, go (half_way_there : Run n) v = (-1 : ℂ) • v := fun v => by rw [go_is, halfway_is, neg_mulVec, one_mulVec]; ext a; simp
  have gs : ∀ (u : Run n) (c : ℂ) v, go u (c • v) = c • go u v := fun u c v => by rw [go_is, go_is, mulVec_smul]
  rw [arrival, own_two, own_two, own_two, go_two, go_two, home hl.1, pb, hl.2, own_two, own_two, own_two, go_two, hw, gs, gs, pb, own_smul, own_smul, own_smul, ← go_is]
  ext a; simp; ring

/-- the devices one inside the other: for every setting of the ones before, all settings of the next -/
def inTurn : List (Merged n) → Merged n
  | [] => nothing
  | S :: Ds => andThen S (inTurn Ds)

theorem mat_inTurn (Ds : List (Merged n)) : mat (inTurn Ds) = (Ds.map mat).reverse.prod := by
  induction Ds with
  | nil => simp [inTurn, mat_nothing]
  | cons S Ds ih => rw [inTurn, mat_andThen, ih, List.map_cons, List.reverse_cons, List.prod_append]; simp

/-- **the whole run** of the devices together: every arrival once -/
noncomputable def together (look : Run n) (Ds : List (Merged n)) : Run n := (inTurn Ds).flatMap (arrival look)

/-- **One inside the other multiplies.** Whatever devices there are, each given by itself, the run comes home, and it adds up to the product of what each comes to -/
theorem one_inside_the_other {look : Run n} {c : ℂ} (hl : Looks look c) (Ds : List (Merged n)) :
    mat1 (together look Ds) = 1 ∧ ∀ v, own (together look Ds) v = c • ((Ds.map mat).reverse.prod *ᵥ v) := by
  have go' : ∀ S : Merged n, mat1 (S.flatMap (arrival look)) = 1 ∧ ∀ v, own (S.flatMap (arrival look)) v = c • (mat S *ᵥ v) := fun S => by
    induction S with
    | nil => exact ⟨by simp [mat1], fun v => by simp [own, mat]⟩
    | cons p S ih =>
      refine ⟨by rw [List.flatMap_cons, mat1_two, ih.1, arrival_home hl, one_mul], fun v => ?_⟩
      rw [List.flatMap_cons, one_after_another (arrival_home hl p), ih.2, arrival_counts hl, ← smul_add, ← add_mulVec]; simp [mat]
  rw [← mat_inTurn]; exact go' _

/-- **What is there already stays as it is.** To put one more device behind the others is to go on from each arrival with each of its settings -/
theorem one_more_inside (Ds : List (Merged n)) (S : Merged n) : inTurn (Ds ++ [S]) = andThen (inTurn Ds) S := by
  have a : ∀ S T V : Merged n, andThen S (andThen T V) = andThen (andThen S T) V := fun S T V => by
    simp only [andThen, List.flatMap_assoc, List.map_flatMap, List.flatMap_map, List.map_map]
    refine List.flatMap_congr fun u _ => List.flatMap_congr fun v _ => List.map_congr_left fun w _ => ?_
    simp [Function.comp]
  induction Ds with
  | nil => simp [inTurn, nothing, andThen]
  | cons T Ds ih => rw [List.cons_append, inTurn, ih, a, inTurn]

/-- and a setting does to an arrival what it does to any reading. It needs to know nothing of where that comes from -/
theorem it_takes_what_comes (u s : Run n) (x : Reading n) : run (u ++ s) x = run s (run u x) := run_append u s x

/-- **The price:** the arrivals multiply -/
theorem the_price (Ds : List (Merged n)) : (inTurn Ds).length = (Ds.map List.length).prod := by
  induction Ds with
  | nil => simp [inTurn, nothing]
  | cons S Ds ih =>
    have : ∀ S V : Merged n, (andThen S V).length = S.length * V.length := fun S V => by simp [andThen, List.length_flatMap]
    rw [inTurn, this, ih, List.map_cons, List.prod_cons]

/-! ## 3. A source, a gate, a record, a second gate -/

/-- the device that lets one group through: as it is, and once more with half a round of all the others -/
theorem let_through (g : Fin n → Prop) [DecidablePred g] : ∃ K : Merged n, K.length = 2 ∧ mat K = (2 : ℂ) • diagonal fun a => if g a then 1 else 0 := by
  obtain ⟨p, hp⟩ := Simple.turned (Movers.mv n) fun a => if g a then 0 else 2
  refine ⟨[[], p], rfl, ?_⟩
  have e : mat ([[], p] : Merged n) = 1 + mat1 p := by simp [mat, mat1_nil]
  rw [e, mat1_is, hp]; ext a b
  by_cases q : a = b
  · subst q; by_cases h : g a <;> simp [h, I_sq]; norm_num
  · simp [q]

/-- **The question, answered.** There is one look for all. Any gate can be made beforehand. A source, a gate, a record that lets the group `g` through, and a second gate together make one run that comes home, and it adds up to what quantum theory says, but for one number common to all strips -/
theorem gates_in_a_row (hn : 2 ≤ n) (ex : ∀ a b : Fin n, a ≠ b → ∃ c, Movers.mv n c = Equiv.swap a b) : ∃ look : Run n,
    (∀ G : Matrix (Fin n) (Fin n) 𝔾, ∃ S : Merged n, mat S = (2 : ℂ) • cx G) ∧
    (∀ (P S T : Merged n) (x : Reading n), run (together look [P, S, T]) x = x ∧ own (together look [P, S, T]) (vec x) = (2 + 2 * I : ℂ) • (mat T *ᵥ (mat S *ᵥ (mat P *ᵥ vec x)))) ∧
    ∀ (g : Fin n → Prop) [DecidablePred g], ∃ K : Merged n, ∀ (P S T : Merged n) (x : Reading n), run (together look [P, S, K, T]) x = x ∧
      own (together look [P, S, K, T]) (vec x) = (4 + 4 * I : ℂ) • (mat T *ᵥ fun a => if g a then (mat S *ᵥ (mat P *ᵥ vec x)) a else 0) := by
  obtain ⟨look, hl⟩ := there_is_a_look hn ex
  have same : ∀ {w : Run n}, mat1 w = 1 → ∀ x, run w x = x := fun {w} h x => by
    have e : vec (run w x) = vec x := by rw [vec_run, h, one_mulVec]
    have one : ∀ p q : Bool × Bool, val p = val q → p = q := by
      rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [val, Complex.ext_iff] <;> norm_num
    exact funext fun r => one _ _ (congrFun e r)
  refine ⟨look, every_doubled, fun P S T x => ⟨same (one_inside_the_other hl _).1 x, ?_⟩, fun g _ => ?_⟩
  · rw [(one_inside_the_other hl _).2]; simp [mulVec_mulVec]
  · obtain ⟨K, -, hK⟩ := let_through g
    refine ⟨K, fun P S T x => ⟨same (one_inside_the_other hl _).1 x, ?_⟩⟩
    have cut : ∀ v : Fin n → ℂ, mat K *ᵥ v = (2 : ℂ) • fun a => if g a then v a else 0 := fun v => by
      rw [hK, smul_mulVec]; congr 1; funext a; rw [mulVec_diagonal]; split_ifs <;> simp
    rw [(one_inside_the_other hl _).2]
    have r : ([P, S, K, T].map mat).reverse.prod *ᵥ vec x = mat T *ᵥ (mat K *ᵥ (mat S *ᵥ (mat P *ᵥ vec x))) := by simp [mulVec_mulVec]
    rw [r, cut, mulVec_smul, smul_smul]; congr 1; ring

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.one_after_another
#print axioms Minimal.Stages.Own.one_reading_is_handed_on
#print axioms Minimal.Stages.Own.one_inside_the_other
#print axioms Minimal.Stages.Own.one_more_inside
#print axioms Minimal.Stages.Own.the_price
#print axioms Minimal.Stages.Own.gates_in_a_row
