/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import WhatIsDoneElsewhere
import PaperOwn

/-!
# A device can keep the sums and no trace of the order or of a round, and then find by any rule

A device has finitely many conditions, and for each signal (which strip, which side, marked or not) a rule for what becomes of them. This one goes one place on for each signal that is marked, and one back for each that isn't, a wheel for each side of each strip (`keeper`).

It keeps no trace of the order of the signals, and none of a round. Yet for runs up to any given length it finds by any rule that goes by the sums (`any_rule_by_the_sums`).

* By the fourth power, two mirrors side by side are noticed: 12 times in 18 before, and 16 in 18 after (`it_notices_the_mirrors`).
* By the rule "all alike, if all five are there, and else the squares", the order of two questions is noticed: 1/5 against 16/35 (`it_notices_the_order_of_asking`).

So neither of these two rules, nor the condition on what is done elsewhere, is a theorem of what a device may keep.
-/
set_option autoImplicit false
open Complex

namespace Minimal.Stages.Own
open Simple (turn val)
variable {n : ℕ}

/-- all the moments of a run, strip by strip; a moment is the strip and the place at which it stands then -/
def moments (x : Runs n) : List (Fin n × Bool × Bool) := (List.finRange n).flatMap fun s => (x s).map fun m => (s, m)
/-- what is left of a condition after some signals -/
def after (D : Device n) (c : D.Cond) (l : List (Signal n)) : D.Cond := l.foldl D.gets c
/-- from any condition: signals in another order leave the same -/
def KeepsNoOrder (D : Device n) : Prop := ∀ l l' : List (Signal n), l.Perm l' → ∀ c, after D c l = after D c l'
/-- from any condition: a round at a strip leaves things as they were -/
def KeepsNoRound (D : Device n) : Prop := ∀ s m c, after D c (signals [(s, m), (s, turn m), (s, turn (turn m)), (s, turn (turn (turn m)))]) = c
/-- so it keeps no trace of the order in the article's sense -/
theorem as_in_the_article [Movers] (D : Device n) (h : KeepsNoOrder D) : D.NoTrace := fun _ _ _ _ p => h _ _ p D.first

/-- marked signals less the others -/
def one (b : Bool) : ℤ := if b then 1 else -1
def more (l : List (Signal n)) (s : Fin n) (b : Bool) : ℤ := (l.map fun g => if g.1 = (s, b) then one g.2 else 0).sum
/-- the sums of a list of moments, two for each strip -/
def both (F : List (Fin n × Bool × Bool)) : Fin n → Bool → ℤ := more (signals F)

/-- a wheel of `K` places for each side of each strip, and which start it was -/
abbrev Wheels (n K R : ℕ) : Type := (Fin n → Bool → ZMod K) × Fin R
/-- one place on for a marked signal, and one back for any other -/
def onOrBack (K R : ℕ) (c : Wheels n K R) (g : Signal n) : Wheels n K R := (fun s b => c.1 s b + ((if g.1 = (s, b) then one g.2 else 0 : ℤ) : ZMod K), c.2)
/-- **the keeper of the sums,** started at `r` -/
def keeper (K R : ℕ) (r : Fin R) : Device n where
  Cond := Wheels n K R
  first := (0, r)
  gets := onOrBack K R
theorem keeper_after (K R : ℕ) (l : List (Signal n)) (c : Wheels n K R) : l.foldl (onOrBack K R) c = (fun s b => c.1 s b + ((more l s b : ℤ) : ZMod K), c.2) := by
  induction l generalizing c with
  | nil => simp [more]
  | cons g l ih =>
    rw [List.foldl_cons, ih]; refine Prod.ext (funext fun s => funext fun b => ?_) rfl
    simp only [onOrBack, more, List.map_cons, List.sum_cons]; push_cast; ring
/-- how the keeper ends, started at `r`, after the moments `F` -/
def ended (K R : ℕ) (r : Fin R) (F : List (Fin n × Bool × Bool)) : Wheels n K R := after (keeper K R r) (keeper K R r).first (signals F)
theorem ended_is (K R : ℕ) (r : Fin R) (F : List (Fin n × Bool × Bool)) : ended K R r F = (fun s b => ((both F s b : ℤ) : ZMod K), r) := by
  refine (keeper_after K R (signals F) (0, r)).trans (Prod.ext (funext fun s => funext fun b => ?_) rfl); exact zero_add _
theorem no_trace_of_order (K R : ℕ) (r : Fin R) : KeepsNoOrder (keeper (n := n) K R r) := fun l l' p (c : Wheels n K R) => by
  show l.foldl (onOrBack K R) c = l'.foldl (onOrBack K R) c
  have : more l = more l' := funext fun s => funext fun b => (p.map _).sum_eq
  rw [keeper_after, keeper_after, this]
theorem more_flat {ι : Type*} (L : List ι) (f : ι → List (Signal n)) (s : Fin n) (b : Bool) : more (L.flatMap f) s b = (L.map fun a => more (f a) s b).sum := by
  induction L with
  | nil => simp [more]
  | cons a L ih => simp only [more, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
/-- each moment gives one signal from each side -/
theorem both_is (F : List (Fin n × Bool × Bool)) (s : Fin n) (b : Bool) : both F s b = (F.map fun m => if m.1 = s then one (if b then m.2.1 else m.2.2) else 0).sum := by
  rw [both, signals, more_flat]; congr 1; refine List.map_congr_left fun m _ => ?_
  obtain ⟨t, p, r⟩ := m
  by_cases ts : t = s <;> cases b <;> simp [more, ts, shown]
theorem no_trace_of_a_round (K R : ℕ) (r : Fin R) : KeepsNoRound (keeper (n := n) K R r) := fun s m (c : Wheels n K R) => by
  show (signals [(s, m), (s, turn m), (s, turn (turn m)), (s, turn (turn (turn m)))]).foldl (onOrBack K R) c = c
  have : more (signals [(s, m), (s, turn m), (s, turn (turn m)), (s, turn (turn (turn m)))]) = fun _ _ => 0 := funext fun t => funext fun b => by
    refine (both_is _ t b).trans ?_
    obtain ⟨p, r⟩ := m
    by_cases st : s = t
    · subst st; cases p <;> cases r <;> cases b <;> simp [turn, one]
    · simp [st]
  rw [keeper_after, this]; simp

theorem both_moments (x : Runs n) (s : Fin n) (b : Bool) : both (moments x) s b = ((x s).map fun m => one (if b then m.1 else m.2)).sum := by
  rw [both_is, moments]
  have : ∀ L : List (Fin n), (((L.flatMap fun s => (x s).map fun m => (s, m)).map fun m => if m.1 = s then one (if b then m.2.1 else m.2.2) else 0) : List ℤ).sum =
      (L.map fun t => if t = s then ((x s).map fun m => one (if b then m.1 else m.2)).sum else 0).sum := fun L => by
    induction L with
    | nil => rfl
    | cons t L ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]; congr 1
      by_cases ts : t = s
      · subst ts; simp [Function.comp_def]
      · simp [ts, Function.comp_def]
  rw [this, ← Fin.sum_univ_def]; simp
/-- they are the two sides of what the moments come to -/
theorem both_sums (x : Runs n) (s : Fin n) : comesTo (x s) = both (moments x) s true + both (moments x) s false * I := by
  rw [both_moments, both_moments]
  induction x s with
  | nil => simp [comesTo]
  | cons m l ih =>
    have c : comesTo (m :: l) = val m + comesTo l := by simp [comesTo]
    rw [c, ih]; simp only [List.map_cons, List.sum_cons, val, one]; push_cast
    obtain ⟨p, r⟩ := m; cases p <;> cases r <;> simp <;> ring
theorem both_small (F : List (Fin n × Bool × Bool)) (s : Fin n) (b : Bool) : |both F s b| ≤ often s F := by
  rw [both_is]
  induction F with
  | nil => simp [often]
  | cons m F ih =>
    rw [List.map_cons, List.sum_cons, often, List.countP_cons, ← often]; push_cast
    refine (abs_add_le _ _).trans ?_
    have : |if m.1 = s then one (if b then m.2.1 else m.2.2) else 0| ≤ if decide (m.1 = s) = true then (1 : ℤ) else 0 := by unfold one; split_ifs <;> simp_all
    linarith

/-- **any rule that goes by the sums.** `W` says how much each strip counts for, given all the sums. There are `R` devices, one device started in `R` ways, with finitely many conditions and no trace of order or of a round;
and of the `R` starts the part that ends at `o` is what `W` gives it, for every list of moments with no more than `L` at a strip -/
theorem any_rule_by_the_sums (n0 : 0 < n) (W : (Fin n → Bool → ℤ) → Fin n → ℕ) (L : ℕ) :
    ∃ (R K : ℕ) (found : Wheels n K R → Fin n), 0 < R ∧ 0 < K ∧ (∀ r, KeepsNoOrder (keeper (n := n) K R r)) ∧ (∀ r, KeepsNoRound (keeper (n := n) K R r)) ∧
      ∀ F : List (Fin n × Bool × Bool), (∀ s, often s F ≤ L) → ∑ s, W (both F) s ≠ 0 → ∀ o,
        ((Finset.univ.filter fun r => found (ended K R r F) = o).card : ℚ) / R = W (both F) o / (∑ s, W (both F) s : ℕ) := by
  classical
  let Box : Finset (Fin n → Bool → ℤ) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-L : ℤ) L
  let R : ℕ := ∏ ψ ∈ Box, max 1 (∑ s, W ψ s)
  have R0 : 0 < R := Finset.prod_pos fun _ _ => by positivity
  have K0 : NeZero (2 * L + 1) := ⟨by omega⟩
  -- share out the `R` starts
  have out : ∀ ψ, ∃ f : Fin R → Fin n, ψ ∈ Box → ∑ s, W ψ s ≠ 0 → ∀ o, (Finset.univ.filter fun r => f r = o).card * ∑ s, W ψ s = R * W ψ o := fun ψ => by
    by_cases ok : ψ ∈ Box ∧ ∑ s, W ψ s ≠ 0
    · obtain ⟨e, he⟩ : ∑ s, W ψ s ∣ R := by
        have := Finset.dvd_prod_of_mem (fun ψ => max 1 (∑ s, W ψ s)) ok.1
        rwa [max_eq_right (Nat.one_le_iff_ne_zero.2 ok.2)] at this
      have card : Fintype.card (Fin R) = Fintype.card (Σ o : Fin n, Fin (e * W ψ o)) := by
        rw [Fintype.card_sigma]; simp only [Fintype.card_fin]; rw [← Finset.mul_sum, he, mul_comm]
      let E := Fintype.equivOfCardEq card
      refine ⟨fun r => (E r).1, fun _ _ o => ?_⟩
      have : (Finset.univ.filter fun r => (E r).1 = o).card = e * W ψ o := by
        rw [← Fintype.card_subtype, ← Fintype.card_fin (e * W ψ o)]
        exact Fintype.card_congr ((E.subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype (β := fun o => Fin (e * W ψ o)) o))
      rw [this, he]; ring
    · exact ⟨fun _ => ⟨0, n0⟩, fun a b => absurd ⟨a, b⟩ ok⟩
  choose f hf using out
  refine ⟨R, 2 * L + 1, fun c => f (fun s b => (c.1 s b).valMinAbs) c.2, R0, by omega, no_trace_of_order _ _, no_trace_of_a_round _ _, fun F hF W0 o => ?_⟩
  have inBox : both F ∈ Box := by
    simp only [Box, Fintype.mem_piFinset, Finset.mem_Icc]
    exact fun s b => abs_le.1 ((both_small F s b).trans (by exact_mod_cast hF s))
  have back : ∀ s b, (((both F s b : ℤ) : ZMod (2 * L + 1))).valMinAbs = both F s b := fun s b => by
    have := abs_le.1 ((both_small F s b).trans (Nat.cast_le.2 (hF s)))
    exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by constructor <;> push_cast <;> omega⟩
  have ends : ∀ r : Fin R, f (fun s b => ((ended (2 * L + 1) R r F).1 s b).valMinAbs) (ended (2 * L + 1) R r F).2 = f (both F) r := fun r => by
    rw [ended_is]; congr 1; funext s b; exact back s b
  simp only [ends]
  have := hf (both F) inBox W0 o
  rw [div_eq_div_iff (by positivity) (by exact_mod_cast W0)]; exact_mod_cast this.trans (mul_comm _ _)

/-! ## The two cases -/

/-- the fourth power -/
def fourth_power (ψ : Fin n → Bool → ℤ) (s : Fin n) : ℕ := (ψ s false ^ 2 + ψ s true ^ 2).toNat ^ 2
/-- all alike if every strip has something, and else the squares -/
def alikeIfAll (ψ : Fin n → Bool → ℤ) (s : Fin n) : ℕ := if ∀ t, ψ t false ≠ 0 ∨ ψ t true ≠ 0 then 1 else (ψ s false ^ 2 + ψ s true ^ 2).toNat
/-- what a rule gives strip `o` -/
def gives (W : (Fin n → Bool → ℤ) → Fin n → ℕ) (x : Runs n) (o : Fin n) : ℚ := W (both (moments x)) o / (∑ s, W (both (moments x)) s : ℕ)

/-- one moment each at the first three of four strips -/
def three : Runs 4 := ![[(true, true)], [(true, true)], [(true, true)], []]
/-- **by the fourth power two mirrors side by side are noticed:** at the first two 12 times in 18 before, and 16 in 18 after -/
theorem it_notices_the_mirrors : gives fourth_power three 0 + gives fourth_power three 1 = 12 / 18 ∧ gives fourth_power (mirrors 0 1 2 3 three) 0 + gives fourth_power (mirrors 0 1 2 3 three) 1 = 16 / 18 := by
  have a : ∀ s, fourth_power (both (moments three)) s = (![4, 4, 4, 0] : Fin 4 → ℕ) s := by decide
  have b : ∀ s, fourth_power (both (moments (mirrors 0 1 2 3 three))) s = (![64, 0, 4, 4] : Fin 4 → ℕ) s := by decide
  constructor
  · unfold gives; simp only [a]; simp [Fin.sum_univ_succ]; norm_num
  · unfold gives; simp only [b]; simp [Fin.sum_univ_succ]; norm_num

/-- two moments at the first of five strips, and one at each other -/
def fiveOf : Runs 5 := ![[(true, true), (true, true)], [(true, true)], [(true, true)], [(true, true)], [(true, true)]]
/-- **by the other rule the order of two questions is noticed:** found at the first strip 1 in 5, but "not at the last, and then at the first" 16 in 35 -/
theorem it_notices_the_order_of_asking : gives alikeIfAll fiveOf 0 = 1 / 5 ∧ (1 - gives alikeIfAll fiveOf 4) * gives alikeIfAll (without 4 fiveOf) 0 = 16 / 35 := by
  have a : ∀ s, alikeIfAll (both (moments fiveOf)) s = 1 := by decide
  have b : ∀ s, alikeIfAll (both (moments (without 4 fiveOf))) s = (![8, 2, 2, 2, 0] : Fin 5 → ℕ) s := by decide
  constructor
  · unfold gives; simp only [a]; simp
  · unfold gives; simp only [a, b]; simp [Fin.sum_univ_succ]; norm_num

end Minimal.Stages.Own
