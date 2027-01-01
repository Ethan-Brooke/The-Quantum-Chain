/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import OneDivision

/-!

**A record stays, and the squares follow.** Two that cancel leave nothing, and what happens at another strip doesn't matter, are proved here and not put in. So are the pairs.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)

/-! ## 1. On the machine: a step and a record -/

/-- a strip with what is recorded of it: its two sides, and which of them are recorded -/
abbrev Marked := (Bool × Bool) × (Bool × Bool)
/-- ask the first side: if it is marked, it is recorded -/
def askFirst (s : Marked) : Marked := (s.1, (s.2.1 || s.1.1, s.2.2))
/-- a step: a recorded side stays, and the other is crossed; with nothing recorded it is the turn -/
def onward (s : Marked) : Marked := match s.2 with
  | (false, false) => (turn s.1, s.2)
  | (true, false) => ((s.1.1, !s.1.2), s.2)
  | (false, true) => ((!s.1.1, s.1.2), s.2)
  | (true, true) => s

/-- **on one strip the order matters:** a step and then the question is not the question and then a step -/
theorem on_one_strip_the_order_matters : ∃ s, onward (askFirst s) ≠ askFirst (onward s) := ⟨((true, true), (false, false)), by decide⟩
/-- **on two strips it doesn't,** whatever is done at each -/
theorem on_two_strips_it_does_not {n : ℕ} {a b : Fin n} (ab : a ≠ b) (f g : Marked → Marked) (x : Fin n → Marked) :
    Function.update (Function.update x a (f (x a))) b (g (Function.update x a (f (x a)) b)) = Function.update (Function.update x b (g (x b))) a (f (Function.update x b (g (x b)) a)) := by
  rw [Function.update_of_ne ab.symm, Function.update_of_ne ab, Function.update_comm ab]

/-! ## 2. Runs and what is done with them -/
variable {n : ℕ}

/-- a run: what moments each strip had -/
abbrev Runs (n : ℕ) := Fin n → List (Bool × Bool)
/-- the opposite moment, two steps on -/
def away (m : Bool × Bool) : Bool × Bool := turn (turn m)
noncomputable def comesTo (l : List (Bool × Bool)) : ℂ := (l.map val).sum
def cycle : List (Bool × Bool) := [(true, true), turn (true, true), turn (turn (true, true)), turn (turn (turn (true, true)))]
/-- a strip that is there goes round once more -/
def again (l : List (Bool × Bool)) : List (Bool × Bool) := if l = [] then [] else l ++ cycle
/-- two mirrors side by side, one between `a` and `b`, one between `c` and `d`: each moment goes to both sides, and from the second to the second it goes as its opposite -/
def mirrors (a b c d : Fin n) (x : Runs n) : Runs n := fun s =>
  if s = a then x a ++ x b else if s = b then x a ++ (x b).map away else if s = c then x c ++ x d else if s = d then x c ++ (x d).map away else x s
def without (s : Fin n) (x : Runs n) : Runs n := Function.update x s []
def only (o : Fin n) (x : Runs n) : Runs n := Function.update (fun _ => []) o (x o)

/-- **a record stays.** `q x o` is how often, of all the times, strip `o` is found after the run `x` -/
structure ARecordStays (q : Runs n → Fin n → ℝ) : Prop where
  share : ∀ x o, 0 ≤ q x o
  found : ∀ x s m, x s = [m] → 0 < q x s
  nothing : ∀ x s, x s = [] → q x s = 0
  /-- nothing keeps the order of the single signals -/
  order : ∀ x y, (∀ s, comesTo (x s) = comesTo (y s) ∧ (x s).length = (y s).length) → q x = q y
  /-- is it at `o`? is it at `s`? asked in either order: "at `o`, and not at `s`" comes equally often -/
  either : ∀ x s o, s ≠ o → q x o * (1 - q (only o x) s) = (1 - q x s) * q (without s x) o
  /-- a step of all moves it from no strip to another -/
  step : ∀ x, q (fun s => (x s).map turn) = q x
  /-- nor does going round once more -/
  round : ∀ x, q (fun s => again (x s)) = q x
  /-- a mirror passes nothing to the other mirror -/
  mirror : ∀ a b c d x, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → (∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → x s = []) →
    q (mirrors a b c d x) a + q (mirrors a b c d x) b = q x a + q x b

/-! ## 3. Sums -/
theorem comesTo_two (l r : List (Bool × Bool)) : comesTo (l ++ r) = comesTo l + comesTo r := by simp [comesTo]
theorem comesTo_turned (l : List (Bool × Bool)) : comesTo (l.map turn) = I * comesTo l := by
  induction l with
  | nil => simp [comesTo]
  | cons m l ih => simp only [comesTo, List.map_cons, List.sum_cons] at ih ⊢; rw [ih, Simple.val_turn]; ring
theorem comesTo_away (l : List (Bool × Bool)) : comesTo (l.map away) = -comesTo l := by
  have : l.map away = (l.map turn).map turn := by simp [away]
  rw [this, comesTo_turned, comesTo_turned]; linear_combination comesTo l * I_mul_I
/-- **two that cancel** -/
def pair : List (Bool × Bool) := [(true, true), away (true, true)]
theorem comesTo_pair : comesTo pair = 0 := by
  have := comesTo_away [(true, true)]; simp only [comesTo, pair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this ⊢; rw [add_zero] at this; rw [this]; ring
theorem comesTo_cycle : comesTo cycle = 0 := by
  simp only [comesTo, cycle, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Simple.val_turn]; linear_combination (val (true, true) * (1 + I)) * I_mul_I
theorem as_whole_numbers (l : List (Bool × Bool)) : ∃ x y j : ℤ, comesTo l = (1 + I) * (x + y * I) ∧ x + y = l.length + 2 * j := by
  induction l with
  | nil => exact ⟨0, 0, 0, by simp [comesTo], by simp⟩
  | cons m l ih =>
    obtain ⟨x, y, j, h, e⟩ := ih
    have c : comesTo (m :: l) = val m + comesTo l := by simp [comesTo]
    obtain ⟨p, r⟩ := m
    rw [c, h]; simp only [List.length_cons]; push_cast
    cases p <;> cases r
    · exact ⟨x - 1, y, j - 1, by simp [val]; ring, by omega⟩
    · exact ⟨x, y + 1, j, by simp [val]; linear_combination (-1 : ℂ) * I_mul_I, by omega⟩
    · exact ⟨x, y - 1, j - 1, by simp [val]; linear_combination I_mul_I, by omega⟩
    · exact ⟨x + 1, y, j, by simp [val]; ring, by omega⟩
theorem one_way_only {x y u v : ℤ} (h : (1 + I) * ((x : ℂ) + y * I) = (1 + I) * (u + v * I)) : x = u ∧ y = v := by
  have a := congrArg Complex.re h; have b := congrArg Complex.im h
  simp at a b
  constructor
  · have : (x : ℝ) = u := by linarith
    exact_mod_cast this
  · have : (y : ℝ) = v := by linarith
    exact_mod_cast this
theorem had_by_a_run (x y : ℤ) : ∃ l, comesTo l = (1 + I) * (x + y * I) := by
  have rep : ∀ (p : Bool × Bool) (k : ℕ), comesTo (List.replicate k p) = k * val p := fun p k => by simp [comesTo]
  have any : ∀ (p : Bool × Bool) (z : ℤ), ∃ l, comesTo l = z * val p := fun p z => by
    rcases Int.eq_nat_or_neg z with ⟨k, rfl | rfl⟩
    · exact ⟨_, by simpa using rep p k⟩
    · refine ⟨(List.replicate k p).map away, ?_⟩; rw [comesTo_away, rep]; push_cast; ring
  obtain ⟨l, hl⟩ := any (true, true) x; obtain ⟨r, hr⟩ := any (turn (true, true)) y
  exact ⟨l ++ r, by rw [comesTo_two, hl, hr, Simple.val_turn]; simp [val]; ring⟩

/-! ## 4. What happens at another strip doesn't matter -/
namespace ARecordStays
variable {q : Runs n → Fin n → ℝ} (h : ARecordStays q)
include h

/-- first "not at `s`", and then where: the same as asking at once -/
theorem in_two_stages (x : Runs n) {s o : Fin n} (so : s ≠ o) : q x o = (1 - q x s) * q (without s x) o := by
  have := h.either x s o so; rwa [h.nothing (only o x) s (by simp [only, so]), sub_zero, mul_one] at this

/-- take any others away: the two that are left stand to each other as before -/
theorem take_others_away (x : Runs n) {o c : Fin n} (hc : 0 < q x c) (S : Finset (Fin n)) (oS : o ∉ S) (cS : c ∉ S) :
    ∃ k : ℝ, 0 < k ∧ q x o = k * q (fun s => if s ∈ S then [] else x s) o ∧ q x c = k * q (fun s => if s ∈ S then [] else x s) c := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp, by simp⟩
  | insert s S _ ih =>
    simp only [Finset.mem_insert, not_or] at oS cS
    obtain ⟨k, k0, e1, e2⟩ := ih oS.2 cS.2
    set z : Runs n := fun t => if t ∈ S then [] else x t with hz
    have w : without s z = fun t => if t ∈ insert s S then [] else x t := by
      funext t; by_cases ts : t = s
      · subst ts; simp [without]
      · simp [without, hz, ts]
    have a := h.in_two_stages z (Ne.symm oS.1); have b := h.in_two_stages z (Ne.symm cS.1)
    rw [w] at a b
    have zc : 0 < q z c := by rw [e2] at hc; exact (mul_pos_iff_of_pos_left k0).1 hc
    have u : 0 < 1 - q z s := by
      rw [b] at zc; exact pos_of_mul_pos_left zc (h.share _ _)
    exact ⟨k * (1 - q z s), mul_pos k0 u, by rw [e1, a]; ring, by rw [e2, b]; ring⟩

/-- **what happens at another strip doesn't matter:** beside a strip `c` that can be found, how often `o` is found goes by the moments of these two and of no other -/
theorem elsewhere (x y : Runs n) {o c : Fin n} (hx : 0 < q x c) (hy : 0 < q y c) (ec : x c = y c) (eo : x o = y o) : q x o * q y c = q y o * q x c := by
  let S : Finset (Fin n) := Finset.univ.filter fun s => s ≠ o ∧ s ≠ c
  obtain ⟨k, _, a, b⟩ := h.take_others_away x (o := o) hx S (by simp [S]) (by simp [S])
  obtain ⟨j, _, a', b'⟩ := h.take_others_away y (o := o) hy S (by simp [S]) (by simp [S])
  have e : (fun s => if s ∈ S then [] else x s) = fun s => if s ∈ S then [] else y s := by
    funext s; by_cases hs : s ∈ S
    · simp [hs]
    · rw [if_neg hs, if_neg hs]
      have : s = o ∨ s = c := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] at hs; exact hs
      rcases this with rfl | rfl <;> assumption
  rw [e] at a b
  rw [a, b, a', b']; ring

end ARecordStays

/-! ## 5. One strip beside another that has one moment -/

/-- `o` with the moments `l`, beside `c` with one -/
def beside (c o : Fin n) (l : List (Bool × Bool)) : Runs n := fun s => if s = o then l else if s = c then [(true, true)] else []
/-- how often `o` is found, for each time that `c` is -/
noncomputable def g (q : Runs n → Fin n → ℝ) (c o : Fin n) (l : List (Bool × Bool)) : ℝ := q (beside c o l) o / q (beside c o l) c

namespace ARecordStays
variable {q : Runs n → Fin n → ℝ} (h : ARecordStays q)
include h

theorem g_of (x : Runs n) {o c : Fin n} (oc : o ≠ c) (xc : x c = [(true, true)]) : q x o = g q c o (x o) * q x c := by
  have p := h.found x c _ xc
  have p' := h.found (beside c o (x o)) c (true, true) (by simp [beside, oc.symm])
  have := h.elsewhere x (beside c o (x o)) (o := o) p p' (by simp [beside, oc.symm, xc]) (by simp [beside])
  unfold g; field_simp; linarith

theorem g_nil {c o : Fin n} : g q c o [] = 0 := by unfold g; rw [h.nothing _ o (by simp [beside]), zero_div]
theorem g_one {c o : Fin n} (oc : o ≠ c) (m : Bool × Bool) : 0 < g q c o [m] :=
  div_pos (h.found _ o m (by simp [beside])) (h.found _ c (true, true) (by simp [beside, oc.symm]))
theorem g_nonneg (c o : Fin n) (l) : 0 ≤ g q c o l := div_nonneg (h.share _ _) (h.share _ _)
theorem g_order (c o : Fin n) {l r : List (Bool × Bool)} (e : comesTo l = comesTo r) (k : l.length = r.length) : g q c o l = g q c o r := by
  have : q (beside c o l) = q (beside c o r) := h.order _ _ fun s => by
    by_cases so : s = o
    · simp [beside, so, e, k]
    · simp [beside, so]
  unfold g; rw [this]

/-- **the one factor.** What is done to all strips alike, and moves it from none to another, changes how often `o` is found beside `c` by one factor, whatever moments `o` had -/
theorem one_factor (W : List (Bool × Bool) → List (Bool × Bool)) (W0 : W [] = []) (hW : ∀ x, q (fun s => W (x s)) = q x) {o c d : Fin n} (oc : o ≠ c) (od : o ≠ d) (dc : d ≠ c) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ l, g q c o (W l) = k * g q c o l := by
  refine ⟨g q c d (W [(true, true)]) / g q c d [(true, true)], div_nonneg (h.g_nonneg _ _ _) (h.g_nonneg _ _ _), fun l => ?_⟩
  let x : Runs n := fun s => if s = o then l else if s = d then [(true, true)] else []
  let y' : Runs n := fun s => if s = o then l else if s = d then [(true, true)] else if s = c then [(true, true)] else []
  let y : Runs n := fun s => if s = o then W l else if s = d then W [(true, true)] else if s = c then [(true, true)] else []
  have w' : without c y' = x := by
    funext s; by_cases sc : s = c
    · subst sc; simp [without, x, oc.symm, dc.symm]
    · simp [without, sc, x, y']
  have w : without c y = fun s => W (x s) := by
    funext s; by_cases sc : s = c
    · subst sc; simp [without, x, oc.symm, dc.symm, W0]
    · simp only [without, Function.update_of_ne sc, x, y, sc, if_false]; split_ifs <;> simp [W0]
  have c' := h.found y' c (true, true) (by simp [y', oc.symm, dc.symm])
  have c0 := h.found y c (true, true) (by simp [y, oc.symm, dc.symm])
  have a1 := h.in_two_stages y' oc.symm; have a2 := h.in_two_stages y' dc.symm
  have a3 := h.in_two_stages y oc.symm; have a4 := h.in_two_stages y dc.symm
  rw [w'] at a1 a2; rw [w, hW] at a3 a4
  rw [h.g_of y' oc (by simp [y', oc.symm, dc.symm]), show y' o = l by simp [y']] at a1
  rw [h.g_of y' dc (by simp [y', oc.symm, dc.symm]), show y' d = [(true, true)] by simp [y', od.symm]] at a2
  rw [h.g_of y oc (by simp [y, oc.symm, dc.symm]), show y o = W l by simp [y]] at a3
  rw [h.g_of y dc (by simp [y, oc.symm, dc.symm]), show y d = W [(true, true)] by simp [y, od.symm]] at a4
  have gd := h.g_one dc (true, true)
  rw [div_mul_eq_mul_div, eq_div_iff gd.ne']
  have := mul_pos c' c0
  refine mul_right_cancel₀ this.ne' ?_
  linear_combination (g q c d [(true, true)] * q y' c) * a3 + ((1 - q y c) * q x o) * a2 - (g q c o l * q y' c) * a4 - ((1 - q y c) * q x d) * a1

/-- a step changes nothing -/
theorem g_step {o c d : Fin n} (oc : o ≠ c) (od : o ≠ d) (dc : d ≠ c) (l) : g q c o (l.map turn) = g q c o l := by
  obtain ⟨k, k0, e⟩ := h.one_factor (fun l => l.map turn) rfl h.step oc od dc
  have four : g q c o ((([(true, true)].map turn).map turn).map turn |>.map turn) = k ^ 4 * g q c o [(true, true)] := by rw [e, e, e, e]; ring
  have p := h.g_one oc (true, true)
  have k1 : k ^ 4 = 1 := by
    have : (((([(true, true)] : List (Bool × Bool)).map turn).map turn).map turn).map turn = [(true, true)] := by decide
    rw [this] at four; exact mul_right_cancel₀ p.ne' (by linarith)
  rw [e, (pow_eq_one_iff_of_nonneg k0 (by norm_num)).1 k1, one_mul]
theorem g_away {o c d : Fin n} (oc : o ≠ c) (od : o ≠ d) (dc : d ≠ c) (l) : g q c o (l.map away) = g q c o l := by
  have : l.map away = (l.map turn).map turn := by simp [away]
  rw [this, h.g_step oc od dc, h.g_step oc od dc]

/-- **the mirror treats every state alike** -/
theorem the_mirror {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (l r) :
    g q c a (l ++ r) + g q c b (l ++ r.map away) = (1 + g q c d [(true, true)]) * (g q c a l + g q c b r) := by
  let x : Runs n := fun s => if s = a then l else if s = b then r else if s = c then [(true, true)] else []
  have nd : x d = [] := by simp [x, ad.symm, bd.symm, cd.symm]
  have ot : ∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → x s = [] := fun s h1 h2 h3 _ => by simp [x, h1, h2, h3]
  have m1 := h.mirror a b c d x ab ac ad bc bd cd ot
  have m2 := h.mirror c d a b x cd ac.symm bc.symm ad.symm bd.symm ab fun s h1 h2 h3 h4 => ot s h3 h4 h1 h2
  have sw : mirrors c d a b x = mirrors a b c d x := by
    funext s; unfold mirrors
    by_cases h1 : s = a
    · subst h1; simp [ac, ad]
    by_cases h2 : s = b
    · subst h2; simp [bc, bd, ab.symm]
    simp [h1, h2]
  rw [sw] at m2
  set y := mirrors a b c d x with hy
  have yc : y c = [(true, true)] := by simp [hy, mirrors, ac.symm, bc.symm, nd]; simp [x, ac.symm, bc.symm]
  have yd : y d = [(true, true)] := by simp [hy, mirrors, ad.symm, bd.symm, cd.symm, nd]; simp [x, ac.symm, bc.symm]
  have ya : y a = l ++ r := by simp [hy, mirrors, x, ab.symm]
  have yb : y b = l ++ r.map away := by simp [hy, mirrors, x, ab.symm]
  have xc : x c = [(true, true)] := by simp [x, ac.symm, bc.symm]
  have c0 := h.found y c _ yc
  rw [h.g_of y ac yc, h.g_of y bc yc, h.g_of x ac xc, h.g_of x bc xc, ya, yb, show x a = l by simp [x], show x b = r by simp [x, ab.symm]] at m1
  rw [h.g_of y cd.symm yc, yd, h.nothing x d nd] at m2
  refine mul_right_cancel₀ c0.ne' ?_
  linear_combination m1 - (g q c a l + g q c b r) * m2

/-- both sides of a mirror go alike, and the factor is 2 -/
theorem alike_and_two {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (∀ l, g q c a l = g q c b l) ∧ 1 + g q c d [(true, true)] = 2 := by
  have k0 : 0 < 1 + g q c d [(true, true)] := by have := h.g_nonneg c d [(true, true)]; linarith
  have e : ∀ l, g q c a l = g q c b l := fun l => by
    have u := h.the_mirror ab ac ad bc bd cd l []; have v := h.the_mirror ab ac ad bc bd cd [] l
    simp only [List.append_nil, List.map_nil, List.nil_append, h.g_nil, h.g_away bc bd cd.symm, add_zero, zero_add] at u v
    exact mul_left_cancel₀ k0.ne' (u.symm.trans v)
  refine ⟨e, ?_⟩
  have u := h.the_mirror ab ac ad bc bd cd [(true, true)] []
  simp only [List.append_nil, List.map_nil, h.g_nil, add_zero, ← e] at u
  have p := h.g_one ac (true, true)
  exact mul_right_cancel₀ p.ne' (by linarith)
theorem parallelogram {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (l r) :
    g q c a (l ++ r) + g q c a (l ++ r.map away) = 2 * g q c a l + 2 * g q c a r := by
  obtain ⟨e, k⟩ := h.alike_and_two ab ac ad bc bd cd
  have := h.the_mirror ab ac ad bc bd cd l r; rw [k, ← e, ← e] at this; linarith

/-! ## 6. Two that cancel leave nothing -/

/-- a cancelling pair adds the same to every strip -/
theorem a_pair_adds {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (l) : g q c a (l ++ pair) = g q c a l + g q c a pair := by
  have := h.parallelogram ab ac ad bc bd cd l pair
  rw [h.g_order c a (l := l ++ pair.map away) (r := l ++ pair) (by rw [comesTo_two, comesTo_two, comesTo_away, comesTo_pair, neg_zero]) (by simp)] at this
  linarith

/-- **two that cancel leave nothing.** Go round once more, and the record of where it is stays: so what the pair adds is nought -/
theorem two_that_cancel_leave_nothing {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : g q c a pair = 0 ∧ ∀ l, g q c a (l ++ pair) = g q c a l := by
  have add := h.a_pair_adds ab ac ad bc bd cd
  obtain ⟨k, _, e⟩ := h.one_factor again (by simp [again]) h.round ac ad cd.symm
  have cyc : ∀ l, l ≠ [] → g q c a l + 2 * g q c a pair = k * g q c a l := fun l hl => by
    rw [← e, again, if_neg hl, h.g_order c a (l := l ++ cycle) (r := (l ++ pair) ++ pair) (by simp only [comesTo_two, comesTo_cycle, comesTo_pair, add_zero]) (by simp [cycle, pair]), add, add]; ring
  have u := cyc [(true, true)] (by simp); have v := cyc ([(true, true)] ++ pair) (by simp)
  rw [add] at v
  have p := h.g_one ac (true, true)
  have z : g q c a pair = 0 := by
    have : g q c a pair ^ 2 = 0 := by linear_combination (-1 / 2 : ℝ) * (g q c a [(true, true)] * v - (g q c a [(true, true)] + g q c a pair) * u)
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  exact ⟨z, fun l => by rw [add, z, add_zero]⟩

/-- so nothing is left to go by but what the strip comes to -/
theorem only_what_it_comes_to {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) {l r} (e : comesTo l = comesTo r) : g q c a l = g q c a r := by
  have nought := (h.two_that_cancel_leave_nothing ab ac ad bc bd cd).2
  have pad : ∀ (k : ℕ) l r, comesTo l = comesTo r → l.length = r.length + 2 * k → g q c a l = g q c a r := by
    intro k; induction k with
    | zero => exact fun l r e' k' => h.g_order c a e' (by simpa using k')
    | succ k ih => exact fun l r e' k' => (ih l (r ++ pair) (by rw [comesTo_two, comesTo_pair, add_zero, e']) (by simp [pair]; omega)).trans (nought r)
  obtain ⟨x, y, i, h1, k1⟩ := as_whole_numbers l; obtain ⟨u, v, j, h2, k2⟩ := as_whole_numbers r
  obtain ⟨rfl, rfl⟩ := one_way_only (h1.symm.trans (e.trans h2))
  rcases le_total r.length l.length with le | le
  · exact pad ((l.length - r.length) / 2) l r e (by omega)
  · exact (pad ((r.length - l.length) / 2) r l e.symm (by omega)).symm

/-! ## 7. The squares -/
theorem g_is_the_square {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : ∃ A : ℝ, 0 < A ∧ ∀ l, g q c a l = A * normSq (comesTo l) := by
  choose L hL using had_by_a_run
  have only := @only_what_it_comes_to n q h a b c d ab ac ad bc bd cd
  let f : ℤ → ℤ → ℝ := fun x y => g q c a (L x y)
  have two : ∀ x y u v, f (x + u) (y + v) + f (x - u) (y - v) = 2 * f x y + 2 * f u v := fun x y u v => by
    rw [← h.parallelogram ab ac ad bc bd cd]
    refine congrArg₂ _ (only ?_) (only ?_)
    · rw [comesTo_two, hL, hL, hL]; push_cast; ring
    · rw [comesTo_two, comesTo_away, hL, hL, hL]; push_cast; ring
  have tn : ∀ x y, f (-y) x = f x y := fun x y => by
    show g q c a (L (-y) x) = g q c a (L x y)
    rw [← h.g_step ac ad cd.symm (L x y)]; refine only ?_
    rw [comesTo_turned, hL, hL]; push_cast; linear_combination (-(1 + I) * y : ℂ) * I_mul_I
  have e1 : normSq (1 + I) = 2 := by simp [normSq_apply]; norm_num
  have sq : ∀ l, g q c a l = f 1 0 / 2 * normSq (comesTo l) := fun l => by
    obtain ⟨x, y, j, e, _⟩ := as_whole_numbers l
    have e2 : normSq ((x : ℂ) + y * I) = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by simp [normSq_apply]; ring
    rw [only (e.trans (hL x y).symm), show g q c a (L x y) = f x y from rfl, the_square f two tn, e, normSq_mul, e1, e2]; ring
  refine ⟨_, ?_, sq⟩
  have p := h.g_one ac (true, true); rw [sq] at p
  exact pos_of_mul_pos_left p (normSq_nonneg _)

/-- **A record stays, and the squares follow.** With four strips or more: any two strips are found as often, one beside the other, as the squares of what they come to, after every run -/
theorem the_squares_follow (four : 4 ≤ n) (x : Runs n) (o s : Fin n) : q x o * normSq (comesTo (x s)) = q x s * normSq (comesTo (x o)) := by
  by_cases os : o = s
  · rw [os]
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ({o, s} : Finset (Fin n)) := by
    by_contra hh; push Not at hh
    have := Finset.card_le_card (fun t _ => hh t : (Finset.univ : Finset (Fin n)) ⊆ {o, s}); have := Finset.card_le_two (a := o) (b := s); simp at *; omega
  obtain ⟨d, hd⟩ : ∃ d, d ∉ ({o, s, c} : Finset (Fin n)) := by
    by_contra hh; push Not at hh
    have := Finset.card_le_card (fun t _ => hh t : (Finset.univ : Finset (Fin n)) ⊆ {o, s, c}); have := Finset.card_le_three (a := o) (b := s) (c := c); simp at *; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
  have oc := Ne.symm hc.1; have sc := Ne.symm hc.2; have od := Ne.symm hd.1; have sd := Ne.symm hd.2.1; have cd := Ne.symm hd.2.2
  obtain ⟨A, A0, sq⟩ := h.g_is_the_square os oc od sc sd cd
  have al := (h.alike_and_two os oc od sc sd cd).1
  let y : Runs n := Function.update x c [(true, true)]
  have yc : y c = [(true, true)] := by simp [y]
  have w : without c y = without c x := by simp [without, y]
  have a1 := h.in_two_stages x hc.1; have a2 := h.in_two_stages x hc.2
  have a3 := h.in_two_stages y hc.1; have a4 := h.in_two_stages y hc.2
  rw [w] at a3 a4
  rw [h.g_of y oc yc, sq, show y o = x o by simp [y, oc]] at a3
  rw [h.g_of y sc yc, ← al, sq, show y s = x s by simp [y, sc]] at a4
  have c0 := h.found y c _ yc
  rw [a1, a2]
  by_cases v : 1 - q y c = 0
  · rw [v, zero_mul] at a3 a4
    have z : ∀ t, A * normSq (comesTo (x t)) * q y c = 0 → normSq (comesTo (x t)) = 0 := fun t e => by
      rcases mul_eq_zero.1 e with e | e
      · exact (mul_eq_zero.1 e).resolve_left A0.ne'
      · exact absurd e c0.ne'
    rw [z o a3, z s a4]; ring
  · refine mul_left_cancel₀ (mul_ne_zero v (mul_pos A0 c0).ne') ?_
    linear_combination (-(1 - q x c) * A * q y c * normSq (comesTo (x s))) * a3 + ((1 - q x c) * A * q y c * normSq (comesTo (x o))) * a4

/-- and if one of them is found every time, each strip's share is its square out of all -/
theorem each_share (four : 4 ≤ n) (x : Runs n) (all : ∑ s, q x s = 1) (o : Fin n) : q x o * ∑ s, normSq (comesTo (x s)) = normSq (comesTo (x o)) := by
  rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ => h.the_squares_follow four x o s, ← Finset.sum_mul, all, one_mul]
/-- **where all cancels it is never found,** if there is anything elsewhere -/
theorem never_found (four : 4 ≤ n) (x : Runs n) (o s : Fin n) (e : comesTo (x o) = 0) (ne : comesTo (x s) ≠ 0) : q x o = 0 := by
  have := h.the_squares_follow four x o s; rw [e, map_zero, mul_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (normSq_eq_zero.not.2 ne)
end ARecordStays

/-! ## 8. The squares do keep it -/
noncomputable def shares (x : Runs n) (o : Fin n) : ℝ := normSq (comesTo (x o)) / ∑ s, normSq (comesTo (x s))

theorem the_squares_keep_it : ARecordStays (shares (n := n)) where
  share x o := div_nonneg (normSq_nonneg _) (Finset.sum_nonneg fun _ _ => normSq_nonneg _)
  found x s m e := by
    have p : 0 < normSq (comesTo (x s)) := by
      rw [e, normSq_pos]; obtain ⟨a, b⟩ := m
      intro z; have := congrArg Complex.re z; cases a <;> cases b <;> simp [comesTo, val] at this
    exact div_pos p (lt_of_lt_of_le p (Finset.single_le_sum (f := fun t => normSq (comesTo (x t))) (fun _ _ => normSq_nonneg _) (Finset.mem_univ s)))
  nothing x s e := by simp [shares, e, comesTo]
  order x y e := by funext o; simp only [shares, fun s => (e s).1]
  either x s o so := by
    have z : shares (only o x) s = 0 := by simp [shares, only, so, comesTo]
    rw [z, sub_zero, mul_one]
    have w : ∑ t, normSq (comesTo (without s x t)) = ∑ t, normSq (comesTo (x t)) - normSq (comesTo (x s)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ← Finset.add_sum_erase _ (fun t => normSq (comesTo (x t))) (Finset.mem_univ s)]
      rw [Finset.sum_congr rfl fun t ht => by rw [without, Function.update_of_ne (Finset.ne_of_mem_erase ht)]]
      simp [without, comesTo]
    unfold shares; rw [w, show without s x o = x o by simp [without, so.symm]]
    have os : normSq (comesTo (x o)) ≤ ∑ t, normSq (comesTo (x t)) - normSq (comesTo (x s)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), add_sub_cancel_left]
      exact Finset.single_le_sum (f := fun t => normSq (comesTo (x t))) (fun _ _ => normSq_nonneg _) (Finset.mem_erase.2 ⟨so.symm, Finset.mem_univ o⟩)
    have o0 := normSq_nonneg (comesTo (x o)); have s0 := normSq_nonneg (comesTo (x s))
    by_cases u : ∑ t, normSq (comesTo (x t)) - normSq (comesTo (x s)) = 0
    · have : normSq (comesTo (x o)) = 0 := by linarith
      simp [this]
    · have t : ∑ t, normSq (comesTo (x t)) ≠ 0 := by intro t; apply u; linarith
      field_simp
  step x := by funext o; simp [shares, comesTo_turned, normSq_mul]
  round x := by
    have : ∀ l, comesTo (again l) = comesTo l := fun l => by
      unfold again; split_ifs with e
      · rw [e]
      · rw [comesTo_two, comesTo_cycle, add_zero]
    funext o; simp only [shares, this]
  mirror a b c d x ab ac ad bc bd cd ot := by
    have law : ∀ z w : ℂ, normSq (z + w) + normSq (z + -w) = 2 * (normSq z + normSq w) := fun z w => by simp [normSq_apply]; ring
    have tot : ∀ y : Runs n, (∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → y s = []) → ∑ s, normSq (comesTo (y s)) = (normSq (comesTo (y a)) + normSq (comesTo (y b))) + (normSq (comesTo (y c)) + normSq (comesTo (y d))) := fun y hy => by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin n))) fun s _ hs => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; rw [hy s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2]; simp [comesTo]]
      rw [Finset.sum_insert (by simp [ab, ac, ad]), Finset.sum_insert (by simp [bc, bd]), Finset.sum_insert (by simp [cd]), Finset.sum_singleton]; ring
    unfold shares
    rw [tot x ot, tot (mirrors a b c d x) fun s h1 h2 h3 h4 => by simp [mirrors, h1, h2, h3, h4, ot s h1 h2 h3 h4]]
    simp only [mirrors, if_true, ab.symm, ac.symm, ad.symm, bc.symm, bd.symm, cd.symm, if_false, comesTo_two, comesTo_away]
    rw [← add_div, ← add_div, law, law, ← mul_add, mul_div_mul_left _ _ (two_ne_zero)]

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.on_one_strip_the_order_matters
#print axioms Minimal.Stages.Own.on_two_strips_it_does_not
#print axioms Minimal.Stages.Own.ARecordStays.elsewhere
#print axioms Minimal.Stages.Own.ARecordStays.the_mirror
#print axioms Minimal.Stages.Own.ARecordStays.two_that_cancel_leave_nothing
#print axioms Minimal.Stages.Own.ARecordStays.the_squares_follow
#print axioms Minimal.Stages.Own.ARecordStays.each_share
#print axioms Minimal.Stages.Own.ARecordStays.never_found
#print axioms Minimal.Stages.Own.the_squares_keep_it
