/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import RecordStays

/-!
# What a complete cycle adds to the rules for records

`RecordStays` derives the squares from rules for what a record leaves unchanged. Take away one of them, that a round more at every strip goes unnoticed, and ask no more of "nothing keeps the order" than that whole moments may change places.

Then just one number `v` is left open, from 0 to 1 (`one_number_is_left`): what counts is `v` parts the square of the sum and `1 - v` parts the number of moments. It is the visibility of interference fringes (`how_well_fringes_show`). Each such `v` keeps the other rules (`any_mix_keeps_them`). One round, seen on one run, settles that `v` is 1 (`one_round_settles_it`).

That it is found somewhere, each time, is proved here and need not be put in (`found_somewhere`). Four strips are needed: with three the fourth power keeps every rule (`three_are_not_enough`).

Section 2 repeats the proofs of `RecordStays` from the weaker rule.

*Words.* An *occupant* is a system, and its *places*, also called *strips*, are its basis states. A *run* gives each place a list of *moments*, each of them one of the four states of the elementary unit. What a place *comes to* is the sum of its moments as complex numbers, which is its amplitude up to a common factor. A *round* is a full cycle of four steps. A run is *raw* if no record is made in it and nothing keeps a trace of it.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val)
variable {n : ℕ}

/-! ## 1. The rules, without the round -/

/-- the rules of `RecordStays` without the round, and with less asked of the order: whole moments may change places -/
structure Kept (q : Runs n → Fin n → ℝ) : Prop where
  share : ∀ x o, 0 ≤ q x o
  found : ∀ x s m, x s = [m] → 0 < q x s
  nothing : ∀ x s, x s = [] → q x s = 0
  order : ∀ x y, (∀ s, (x s).Perm (y s)) → q x = q y
  either : ∀ x s o, s ≠ o → q x o * (1 - q (only o x) s) = (1 - q x s) * q (without s x) o
  step : ∀ x, q (fun s => (x s).map turn) = q x
  mirror : ∀ a b c d x, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → (∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → x s = []) →
    q (mirrors a b c d x) a + q (mirrors a b c d x) b = q x a + q x b

theorem ARecordStays.kept {q : Runs n → Fin n → ℝ} (h : ARecordStays q) : Kept q where
  share := h.share
  found := h.found
  nothing := h.nothing
  order x y e := h.order x y fun s => ⟨((e s).map val).sum_eq, (e s).length_eq⟩
  either := h.either
  step := h.step
  mirror := h.mirror

/-! ## 2. What needs no round (the proofs of `RecordStays`, from less) -/
namespace Kept
variable {q : Runs n → Fin n → ℝ} (h : Kept q)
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

end Kept

namespace Kept
variable {q : Runs n → Fin n → ℝ} (h : Kept q)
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
theorem g_perm (c o : Fin n) {l r : List (Bool × Bool)} (e : l.Perm r) : g q c o l = g q c o r := by
  have : q (beside c o l) = q (beside c o r) := h.order _ _ fun s => by
    by_cases so : s = o
    · simp [beside, so, e]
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
end Kept

/-! ## 3. What cancels adds what its number of moments adds, and no more -/

theorem away_pair : ∀ m : Bool × Bool, [m, away m].map away = [away m, m] := by decide
theorem away_other : ∀ m : Bool × Bool, away m ≠ m := by decide

/-- a list that comes to nought is made of pairs that cancel -/
theorem made_of_pairs : ∀ (k : ℕ) (s : List (Bool × Bool)), s.length = k → comesTo s = 0 → s ≠ [] → ∃ m r, s.Perm (r ++ [m, away m]) ∧ comesTo r = 0 := by
  have cnt : ∀ s : List (Bool × Bool), comesTo s = (1 + I) * ((((s.count (true, true) : ℤ) - s.count (away (true, true)) : ℤ) : ℂ) + (((s.count (turn (true, true)) : ℤ) - s.count (away (turn (true, true))) : ℤ) : ℂ) * I) := by
    intro s; induction s with
    | nil => simp [comesTo]
    | cons m s ih =>
      have c : comesTo (m :: s) = val m + comesTo s := by simp [comesTo]
      rw [c, ih]; obtain ⟨x, y⟩ := m
      cases x <;> cases y <;> simp [away, turn, val] <;> ring_nf <;> simp only [I_sq] <;> ring
  intro k s _ z ne
  have e := cnt s; rw [z] at e
  have e' : (1 + I) * (((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * I) = (1 + I) * ((((s.count (true, true) : ℤ) - s.count (away (true, true)) : ℤ) : ℂ) + (((s.count (turn (true, true)) : ℤ) - s.count (away (turn (true, true))) : ℤ) : ℂ) * I) := by
    rw [← e]; simp
  obtain ⟨e1, e2⟩ := one_way_only e'
  obtain ⟨m, t, rfl⟩ := List.exists_cons_of_ne_nil ne
  have like : (m :: t).count m = (m :: t).count (away m) := by
    obtain ⟨x, y⟩ := m
    have d1 : away (true, true) = (false, false) := by decide
    have d2 : away (turn (true, true)) = (true, false) := by decide
    have d3 : turn (true, true) = (false, true) := by decide
    have d4 : away (false, false) = (true, true) := by decide
    have d5 : away (true, false) = (false, true) := by decide
    have d6 : away (false, true) = (true, false) := by decide
    rw [d1] at e1; rw [d2, d3] at e2
    cases x <;> cases y <;> simp only [d1, d4, d5, d6] <;> omega
  have mem : away m ∈ t := by
    have : 0 < (m :: t).count (away m) := by rw [← like]; simp
    rcases List.mem_cons.1 (List.count_pos_iff.1 this) with u | u
    · exact absurd u (away_other m)
    · exact u
  have pm : (m :: t).Perm (t.erase (away m) ++ [m, away m]) := by
    refine ((List.perm_cons_erase mem).cons m).trans ?_
    exact (List.perm_append_comm (l₁ := [m, away m]) (l₂ := t.erase (away m)))
  refine ⟨m, _, pm, ?_⟩
  have s1 : comesTo (m :: t) = comesTo (t.erase (away m) ++ [m, away m]) := (pm.map val).sum_eq
  have s2 : comesTo [m, away m] = 0 := by
    have := comesTo_away [m]; simp only [comesTo, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this ⊢; rw [this]; ring
  rw [z, comesTo_two, s2, add_zero] at s1; exact s1.symm

namespace Kept
variable {q : Runs n → Fin n → ℝ} (h : Kept q)
include h

/-- any two moments that cancel add the same, `g pair`, to whatever is there -/
theorem two_add {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (m : Bool × Bool) (l) :
    g q c a (l ++ [m, away m]) = g q c a l + g q c a pair := by
  have e := h.parallelogram ab ac ad bc bd cd l [m, away m]
  rw [h.g_perm c a (l := l ++ [m, away m].map away) (r := l ++ [m, away m]) (List.Perm.append_left l (by rw [away_pair]; exact List.Perm.swap _ _ _))] at e
  have t : ∀ l, g q c a (l.map turn) = g q c a l := fun l => h.g_step ac ad cd.symm l
  have p : g q c a [m, away m] = g q c a pair := by
    obtain ⟨x, y⟩ := m
    cases x <;> cases y
    · rw [← t pair, ← t (pair.map turn)]; rfl
    · rw [← t pair]; rfl
    · rw [← t pair, ← t (pair.map turn), ← t ((pair.map turn).map turn)]; rfl
    · rfl
  rw [p] at e; linarith

theorem nought_adds {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∀ (k : ℕ) (s : List (Bool × Bool)), s.length = k → comesTo s = 0 → ∀ l, g q c a (l ++ s) = g q c a l + s.length * (g q c a pair / 2) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s hk z l
    by_cases ne : s = []
    · subst ne; simp
    obtain ⟨m, r, p, zr⟩ := made_of_pairs k s hk z ne
    have len : s.length = r.length + 2 := by simpa using p.length_eq
    rw [h.g_perm c a (p.append_left l), ← List.append_assoc, h.two_add ab ac ad bc bd cd, ih r.length (by omega) r rfl zr l, len]; push_cast; ring

/-- **the square and the number.** Beside `c`, strip `a` counts for the square of what it comes to, and for the number of its moments, each with a weight -/
theorem square_and_number {a b c d : Fin n} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∃ A : ℝ, ∀ l, g q c a l = A * normSq (comesTo l) + l.length * (g q c a pair / 2) := by
  choose L hL using had_by_a_run
  set B := g q c a pair / 2 with hB
  have add := fun s z l => h.nought_adds ab ac ad bc bd cd _ s rfl z l
  have only : ∀ {l r}, comesTo l = comesTo r → g q c a l - l.length * B = g q c a r - r.length * B := fun {l r} e => by
    have z1 : comesTo (r.map away ++ r) = 0 := by rw [comesTo_two, comesTo_away]; ring
    have z2 : comesTo (r.map away ++ l) = 0 := by rw [comesTo_two, comesTo_away, e]; ring
    have u := add _ z1 l; have v := add _ z2 r
    have p : (l ++ (r.map away ++ r)).Perm (r ++ (r.map away ++ l)) := by
      refine List.perm_append_comm.trans ?_
      rw [List.append_assoc]
      refine (List.Perm.append_left _ (List.Perm.refl (r ++ l))).trans ?_
      refine (List.perm_append_comm (l₁ := r.map away) (l₂ := r ++ l)).trans ?_
      rw [List.append_assoc]; exact List.Perm.append_left r List.perm_append_comm
    rw [h.g_perm c a p, v] at u
    simp only [List.length_append, List.length_map] at u; push_cast at u; rw [← hB] at u; linarith
  let f : ℤ → ℤ → ℝ := fun x y => g q c a (L x y) - (L x y).length * B
  have two : ∀ x y u v, f (x + u) (y + v) + f (x - u) (y - v) = 2 * f x y + 2 * f u v := fun x y u v => by
    have p := h.parallelogram ab ac ad bc bd cd (L x y) (L u v)
    have e1 : f (x + u) (y + v) = g q c a (L x y ++ L u v) - (L x y ++ L u v).length * B := only (by rw [comesTo_two, hL, hL, hL]; push_cast; ring)
    have e2 : f (x - u) (y - v) = g q c a (L x y ++ (L u v).map away) - (L x y ++ (L u v).map away).length * B := only (by rw [comesTo_two, comesTo_away, hL, hL, hL]; push_cast; ring)
    rw [e1, e2]; simp only [f, List.length_append, List.length_map]; push_cast; linarith
  have tn : ∀ x y, f (-y) x = f x y := fun x y => by
    have e : f (-y) x = g q c a ((L x y).map turn) - ((L x y).map turn).length * B := only (by rw [comesTo_turned, hL, hL]; push_cast; linear_combination (-(1 + I) * y : ℂ) * I_mul_I)
    rw [e, h.g_step ac ad cd.symm, List.length_map]
  have e1 : normSq (1 + I) = 2 := by simp [normSq_apply]; norm_num
  refine ⟨f 1 0 / 2, fun l => ?_⟩
  obtain ⟨x, y, j, e, _⟩ := as_whole_numbers l
  have e2 : normSq ((x : ℂ) + y * I) = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by simp [normSq_apply]; ring
  have := only (e.trans (hL x y).symm)
  rw [show g q c a (L x y) - (L x y).length * B = f x y from rfl, the_square f two tn] at this
  rw [e, normSq_mul, e1, e2]; linarith
end Kept

/-! ## 4. One number is left -/

/-- **a mix:** `v` parts the square of the sum (one moment counts one), and `1 - v` parts the number of moments -/
noncomputable def mix (v : ℝ) (l : List (Bool × Bool)) : ℝ := v * (normSq (comesTo l) / 2) + (1 - v) * l.length
theorem one_is (m : Bool × Bool) : normSq (comesTo [m]) = 2 := by
  obtain ⟨x, y⟩ := m; cases x <;> cases y <;> simp [comesTo, val, normSq_apply] <;> norm_num
theorem mix_one (v : ℝ) (m : Bool × Bool) : mix v [m] = 1 := by simp [mix, one_is]
theorem mix_nil (v : ℝ) : mix v [] = 0 := by simp [mix, comesTo]
theorem mix_nonneg {v : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1) (l) : 0 ≤ mix v l := by
  have := normSq_nonneg (comesTo l); have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
  unfold mix; have : 0 ≤ 1 - v := by linarith
  positivity

namespace Kept
variable {q : Runs n → Fin n → ℝ} (h : Kept q)
include h

/-- which strip it is counted beside makes no difference -/
theorem beside_any {a c c' : Fin n} (ac : a ≠ c) (ac' : a ≠ c') (cc : c ≠ c') (four : 4 ≤ n) (l) : g q c a l = g q c' a l := by
  obtain ⟨b, hb⟩ : ∃ b, b ∉ ({a, c, c'} : Finset (Fin n)) := by
    by_contra hh; push Not at hh
    have := Finset.card_le_card (fun t _ => hh t : (Finset.univ : Finset (Fin n)) ⊆ {a, c, c'}); have := Finset.card_le_three (a := a) (b := c) (c := c'); simp at *; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have k := (h.alike_and_two (Ne.symm hb.1) ac ac' hb.2.1 hb.2.2 cc).2
  let y : Runs n := fun s => if s = a then l else if s = c then [(true, true)] else if s = c' then [(true, true)] else []
  have yc : y c = [(true, true)] := by simp [y, ac.symm]
  have yc' : y c' = [(true, true)] := by simp [y, ac'.symm, cc.symm]
  have ya : y a = l := by simp [y]
  have e1 := h.g_of y ac yc; have e2 := h.g_of y ac' yc'; have e3 := h.g_of y cc.symm yc
  rw [yc', show g q c c' [(true, true)] = 1 by linarith, one_mul] at e3
  rw [ya] at e1 e2; rw [e3] at e2
  exact mul_right_cancel₀ (h.found y c _ yc).ne' (e1.symm.trans e2)

/-- **One number is left.** Without the round, the rules leave one number open, `v` from 0 to 1. Any two strips are found, one beside the other, as often as the mixes of what they had -/
theorem one_number_is_left (four : 4 ≤ n) : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ ∀ x o s, q x o * mix v (x s) = q x s * mix v (x o) := by
  let e : Fin 4 → Fin n := Fin.castLE four
  have ne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j ij => (Fin.castLE_injective four).ne ij
  have n01 := ne 0 1 (by decide); have n02 := ne 0 2 (by decide); have n03 := ne 0 3 (by decide); have n12 := ne 1 2 (by decide); have n13 := ne 1 3 (by decide); have n23 := ne 2 3 (by decide)
  obtain ⟨A, hA⟩ := h.square_and_number n01 n02 n03 n12 n13 n23
  set G : List (Bool × Bool) → ℝ := g q (e 2) (e 0) with hG
  set B := G pair / 2 with hB
  have B0 : 0 ≤ B := div_nonneg (h.g_nonneg _ _ _) (by norm_num)
  have G1 : G [(true, true)] = 1 := by have := (h.alike_and_two n13 n12 n01.symm n23.symm n03.symm n02.symm).2; linarith
  have AB : A * 2 + B = 1 := by have := hA [(true, true)]; rw [one_is] at this; simp at this; linarith
  have A0 : 0 ≤ A := by
    by_contra neg; push Not at neg
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (-A) + 1)
    have kA : 1 + -A < k * (-A) := by
      have : 1 / (-A) < k - 1 := by linarith
      rw [div_lt_iff₀ (by linarith)] at this; linarith
    have k0 : (0 : ℝ) < k := by
      rcases (Nat.cast_nonneg k : (0 : ℝ) ≤ k).lt_or_eq with p | p
      · exact p
      · rw [← p] at kA; linarith
    have c : comesTo (List.replicate k (true, true)) = k * comesTo [(true, true)] := by simp [comesTo]
    have w := hA (List.replicate k (true, true)); have p : 0 ≤ G (List.replicate k (true, true)) := h.g_nonneg _ _ _
    rw [c, normSq_mul, one_is, normSq_natCast, List.length_replicate] at w
    rw [w, show A * (k * k * 2) + k * B = k * (2 * (k * A) + B) by ring] at p
    have := nonneg_of_mul_nonneg_right p k0; linarith
  -- every strip, beside every other, goes by the same count
  have all : ∀ {a c : Fin n}, a ≠ c → ∀ l, g q c a l = G l := by
    have same : ∀ {a a' c : Fin n}, a ≠ c → a' ≠ c → ∀ l, g q c a l = g q c a' l := fun {a a' c} ac ac' l => by
      by_cases aa : a = a'
      · rw [aa]
      obtain ⟨d, hd⟩ : ∃ d, d ∉ ({a, a', c} : Finset (Fin n)) := by
        by_contra hh; push Not at hh
        have := Finset.card_le_card (fun t _ => hh t : (Finset.univ : Finset (Fin n)) ⊆ {a, a', c}); have := Finset.card_le_three (a := a) (b := a') (c := c); simp at *; omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      exact (h.alike_and_two aa ac (Ne.symm hd.1) ac' (Ne.symm hd.2.1) (Ne.symm hd.2.2)).1 l
    intro a c ac l
    by_cases c2 : c = e 2
    · subst c2; exact same ac n02 l
    · obtain ⟨t, ht⟩ : ∃ t, t ∉ ({c, e 2} : Finset (Fin n)) := by
        by_contra hh; push Not at hh
        have := Finset.card_le_card (fun t _ => hh t : (Finset.univ : Finset (Fin n)) ⊆ {c, e 2}); have := Finset.card_le_two (a := c) (b := e 2); simp at *; omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      rw [same ac ht.1 l, h.beside_any ht.1 ht.2 c2 four l, same ht.2 n02 l]
  have Gm : ∀ l, G l = mix (2 * A) l := fun l => by
    have : B = 1 - 2 * A := by linarith
    rw [hA l, mix, this]; ring
  refine ⟨2 * A, by linarith, by linarith, fun x o s => ?_⟩
  by_cases os : o = s
  · rw [os]
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ({o, s} : Finset (Fin n)) := by
    by_contra hh; push Not at hh
    have := Finset.card_le_card (fun t _ => hh t : (Finset.univ : Finset (Fin n)) ⊆ {o, s}); have := Finset.card_le_two (a := o) (b := s); simp at *; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have oc := Ne.symm hc.1; have sc := Ne.symm hc.2
  let y : Runs n := Function.update x c [(true, true)]
  have yc : y c = [(true, true)] := by simp [y]
  have w : without c y = without c x := by simp [without, y]
  have a1 := h.in_two_stages x hc.1; have a2 := h.in_two_stages x hc.2
  have a3 := h.in_two_stages y hc.1; have a4 := h.in_two_stages y hc.2
  rw [w] at a3 a4
  rw [h.g_of y oc yc, all oc, Gm, show y o = x o by simp [y, oc]] at a3
  rw [h.g_of y sc yc, all sc, Gm, show y s = x s by simp [y, sc]] at a4
  have c0 := h.found y c _ yc
  rw [a1, a2]
  by_cases z : 1 - q y c = 0
  · rw [z, zero_mul] at a3 a4
    rw [(mul_eq_zero.1 a3).resolve_right c0.ne', (mul_eq_zero.1 a4).resolve_right c0.ne']; ring
  · refine mul_left_cancel₀ (mul_ne_zero z c0.ne') ?_
    linear_combination (-(1 - q x c) * q y c * mix (2 * A) (x s)) * a3 + ((1 - q x c) * q y c * mix (2 * A) (x o)) * a4

/-- **it is found somewhere, each time,** if any strip counts for anything. Nobody has to put it in: the mirror does it -/
theorem found_somewhere (four : 4 ≤ n) {v : ℝ} (hv : ∀ x o s, q x o * mix v (x s) = q x s * mix v (x o)) (x : Runs n) (s : Fin n) (hs : mix v (x s) ≠ 0) : ∑ o, q x o = 1 := by
  let e : Fin 4 → Fin n := Fin.castLE four
  have ne : ∀ i j : Fin 4, i ≠ j → e i ≠ e j := fun i j ij => (Fin.castLE_injective four).ne ij
  -- one moment, and nothing elsewhere: it is found there each time
  have single : ∀ c : Fin n, q (Function.update (fun _ => []) c [(true, true)]) c = 1 := fun c => by
    obtain ⟨b, hb⟩ : ∃ b, b ∉ ({c} : Finset (Fin n)) := by
      by_contra hh; push Not at hh
      have := Finset.card_le_card (fun t _ => hh t : (Finset.univ : Finset (Fin n)) ⊆ {c}); simp at *; omega
    obtain ⟨d, hd⟩ : ∃ d, d ∉ ({c, b} : Finset (Fin n)) := by
      by_contra hh; push Not at hh
      have := Finset.card_le_card (fun t _ => hh t : (Finset.univ : Finset (Fin n)) ⊆ {c, b}); have := Finset.card_le_two (a := c) (b := b); simp at *; omega
    obtain ⟨u, hu⟩ : ∃ u, u ∉ ({c, b, d} : Finset (Fin n)) := by
      by_contra hh; push Not at hh
      have := Finset.card_le_card (fun t _ => hh t : (Finset.univ : Finset (Fin n)) ⊆ {c, b, d}); have := Finset.card_le_three (a := c) (b := b) (c := d); simp at *; omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb hd hu
    set X : Runs n := Function.update (fun _ => []) c [(true, true)] with hX
    have Xc : X c = [(true, true)] := by simp [X]
    have X0 : ∀ t, t ≠ c → X t = [] := fun t tc => by simp [X, tc]
    have m := h.mirror c b d u X (Ne.symm hb) (Ne.symm hd.1) (Ne.symm hu.1) (Ne.symm hd.2) (Ne.symm hu.2.1) (Ne.symm hu.2.2) fun t tc _ _ _ => X0 t tc
    set Y := mirrors c b d u X with hY
    have Yc : Y c = [(true, true)] := by simp [hY, mirrors, Xc, X0 b hb]
    have Yb : Y b = [(true, true)] := by simp [hY, mirrors, Xc, X0 b hb, hb]
    have wY : without b Y = X := by
      funext t; by_cases tb : t = b
      · subst tb; simp [without, X0 t hb]
      by_cases tc : t = c
      · subst tc; simp [without, tb, Yc, Xc]
      · have : Y t = [] := by
          simp only [hY, mirrors, if_neg tc, if_neg tb]; split_ifs <;> simp [X0 d hd.1, X0 u hu.1, X0 t tc]
        simp [without, tb, this, X0 t tc]
    have eq := hv Y c b; rw [Yc, Yb, mix_one, mul_one, mul_one] at eq
    have st := h.in_two_stages Y hb; rw [wY] at st
    rw [h.nothing X b (X0 b hb), ← eq, add_zero] at m; rw [← eq] at st
    have p := h.found X c _ Xc
    have : q X c * (1 - q X c) = 0 := by nlinarith
    linarith [(mul_eq_zero.1 this).resolve_left p.ne']
  -- so is anything that counts, alone
  have alone : q (only s x) s = 1 := by
    obtain ⟨c, hc⟩ : ∃ c, c ∉ ({s} : Finset (Fin n)) := by
      by_contra hh; push Not at hh
      have := Finset.card_le_card (fun t _ => hh t : (Finset.univ : Finset (Fin n)) ⊆ {s}); simp at *; omega
    simp only [Finset.mem_singleton] at hc
    let Y : Runs n := Function.update (only s x) c [(true, true)]
    have Yc : Y c = [(true, true)] := by simp [Y]
    have Ys : Y s = x s := by simp [Y, only, Ne.symm hc]
    have w1 : without c Y = only s x := by
      funext t; by_cases tc : t = c
      · subst tc; simp [without, only, hc]
      · simp [without, Y, tc]
    have w2 : without s Y = Function.update (fun _ => []) c [(true, true)] := by
      funext t; by_cases ts : t = s
      · subst ts; simp [without, Ne.symm hc]
      · by_cases tc : t = c
        · subst tc; simp [without, ts, Yc]
        · simp [without, ts, Y, tc, only]
    have s1 := h.in_two_stages Y hc; have s2 := h.in_two_stages Y (Ne.symm hc)
    rw [w1] at s1; rw [w2, single, mul_one] at s2
    have k := hv Y s c; rw [Yc, Ys, mix_one, mul_one] at k
    have p : q Y s ≠ 0 := by rw [k]; exact mul_ne_zero (h.found Y c _ Yc).ne' hs
    rw [show 1 - q Y c = q Y s by linarith] at s1
    exact (mul_left_cancel₀ p (by rw [mul_one]; exact s1)).symm
  -- and the others are put back one at a time
  have back : ∀ T : Finset (Fin n), s ∉ T → ∑ o, q (fun t => if t = s ∨ t ∈ T then x t else []) o = 1 := by
    intro T; induction T using Finset.induction_on with
    | empty =>
      intro _
      have : (fun t => if t = s ∨ t ∈ (∅ : Finset (Fin n)) then x t else []) = only s x := by
        funext t; by_cases ts : t = s
        · subst ts; simp [only]
        · simp [only, ts]
      rw [this, Finset.sum_eq_single s (fun o _ os => h.nothing _ o (by simp [only, os])) (fun k => absurd (Finset.mem_univ s) k), alone]
    | insert t T tT ih =>
      intro sT
      simp only [Finset.mem_insert, not_or] at sT
      have ih := ih sT.2
      set z : Runs n := fun r => if r = s ∨ r ∈ insert t T then x r else [] with hz
      have w : without t z = fun r => if r = s ∨ r ∈ T then x r else [] := by
        funext r; by_cases rt : r = t
        · subst rt; simp [without, tT, Ne.symm sT.1]
        · simp [without, hz, rt]
      have away0 : q (without t z) t = 0 := h.nothing _ t (by simp [without])
      rw [← w] at ih
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at ih ⊢
      rw [away0, zero_add] at ih
      rw [Finset.sum_congr rfl fun o ho => h.in_two_stages z (Finset.ne_of_mem_erase ho).symm, ← Finset.mul_sum, ih]; ring
  have := back (Finset.univ.erase s) (by simp)
  have f : (fun t => if t = s ∨ t ∈ Finset.univ.erase s then x t else []) = x := by
    funext t; by_cases ts : t = s <;> simp [ts]
  rwa [f] at this

/-- **each strip's share is its mix out of all,** and nothing about the total was put in -/
theorem each_share_mixed (four : 4 ≤ n) : ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ ∀ x, (∃ s, mix v (x s) ≠ 0) → ∀ o, q x o * ∑ s, mix v (x s) = mix v (x o) := by
  obtain ⟨v, v0, v1, hv⟩ := h.one_number_is_left four
  refine ⟨v, v0, v1, fun x ⟨s, hs⟩ o => ?_⟩
  rw [Finset.mul_sum, Finset.sum_congr rfl fun t _ => hv x o t, ← Finset.sum_mul, h.found_somewhere four hv x s hs, one_mul]

/-- **One round settles it.** Take one run: one moment at `s`, and at `o` one moment and two that cancel. If a round more at both leaves the shares as they were on this one run, then `v` is 1: the squares, for every run -/
theorem one_round_settles_it (four : 4 ≤ n) (o s : Fin n) (x : Runs n) (xo : x o = [(true, true)] ++ pair) (xs : x s = [(true, true)]) (r : q (fun t => again (x t)) = q x) :
    ∀ y a b, q y a * normSq (comesTo (y b)) = q y b * normSq (comesTo (y a)) := by
  obtain ⟨v, _, _, hv⟩ := h.one_number_is_left four
  have p := h.found x s _ xs
  have e1 := hv x o s; have e2 := hv (fun t => again (x t)) o s
  rw [r] at e2; simp only [xo, xs] at e1 e2
  have c1 : comesTo ([(true, true)] ++ pair) = comesTo [(true, true)] := by rw [comesTo_two, comesTo_pair, add_zero]
  have m1 : mix v ([(true, true)] ++ pair) = v + (1 - v) * 3 := by rw [mix, c1, one_is]; simp [pair]
  have m2 : mix v (again [(true, true)]) = v + (1 - v) * 5 := by rw [again, if_neg (by simp), mix, comesTo_two, comesTo_cycle, add_zero, one_is]; simp [cycle]
  have m3 : mix v (again ([(true, true)] ++ pair)) = v + (1 - v) * 7 := by rw [again, if_neg (by simp), mix, comesTo_two, comesTo_cycle, add_zero, c1, one_is]; simp [cycle, pair]
  rw [mix_one, m1] at e1; rw [m2, m3] at e2
  have v1 : v = 1 := by
    have : q x s * (v - 1) ^ 2 = 0 := by linear_combination (1 / 8 : ℝ) * (e2 - (v + (1 - v) * 5) * e1)
    have := pow_eq_zero_iff (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_left p.ne'); linarith
  intro y a b
  have := hv y a b; simp only [mix, v1] at this; linarith
end Kept

/-! ## 5. Each mix keeps the other rules -/

/-- shares by a count `w` -/
noncomputable def by_ (w : List (Bool × Bool) → ℝ) (x : Runs n) (o : Fin n) : ℝ := w (x o) / ∑ s, w (x s)

/-- **what any count keeps,** if it is nought for nothing, more than nought for one moment, and never less: the shares, and the two questions in either order -/
theorem by_count {w : List (Bool × Bool) → ℝ} (w0 : ∀ l, 0 ≤ w l) (wn : w [] = 0) (w1 : ∀ m, 0 < w [m]) :
    (∀ (x : Runs n) o, 0 ≤ by_ w x o) ∧ (∀ (x : Runs n) s m, x s = [m] → 0 < by_ w x s) ∧ (∀ (x : Runs n) s, x s = [] → by_ w x s = 0) ∧
      ∀ (x : Runs n) s o, s ≠ o → by_ w x o * (1 - by_ w (only o x) s) = (1 - by_ w x s) * by_ w (without s x) o := by
  refine ⟨fun x o => div_nonneg (w0 _) (Finset.sum_nonneg fun _ _ => w0 _), fun x s m e => ?_, fun x s e => by simp [by_, e, wn], fun x s o so => ?_⟩
  · have p : 0 < w (x s) := by rw [e]; exact w1 m
    exact div_pos p (lt_of_lt_of_le p (Finset.single_le_sum (f := fun t => w (x t)) (fun _ _ => w0 _) (Finset.mem_univ s)))
  · have z : by_ w (only o x) s = 0 := by simp [by_, only, so, wn]
    rw [z, sub_zero, mul_one]
    have e : ∑ t, w (without s x t) = ∑ t, w (x t) - w (x s) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ← Finset.add_sum_erase _ (fun t => w (x t)) (Finset.mem_univ s)]
      rw [Finset.sum_congr rfl fun t ht => by rw [without, Function.update_of_ne (Finset.ne_of_mem_erase ht)]]
      simp [without, wn]
    unfold by_; rw [e, show without s x o = x o by simp [without, so.symm]]
    have os : w (x o) ≤ ∑ t, w (x t) - w (x s) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), add_sub_cancel_left]
      exact Finset.single_le_sum (f := fun t => w (x t)) (fun _ _ => w0 _) (Finset.mem_erase.2 ⟨so.symm, Finset.mem_univ o⟩)
    have o0 := w0 (x o); have s0 := w0 (x s)
    by_cases u : ∑ t, w (x t) - w (x s) = 0
    · have : w (x o) = 0 := by linarith
      simp [this]
    · have t : ∑ t, w (x t) ≠ 0 := by intro t; apply u; linarith
      field_simp

/-- a count that keeps the law of the mirror keeps the two mirrors -/
theorem by_mirrors {w : List (Bool × Bool) → ℝ} (wn : w [] = 0) (law : ∀ l r, w (l ++ r) + w (l ++ r.map away) = 2 * (w l + w r)) (a b c d : Fin n) (x : Runs n)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) (ot : ∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → x s = []) :
    by_ w (mirrors a b c d x) a + by_ w (mirrors a b c d x) b = by_ w x a + by_ w x b := by
  have tot : ∀ y : Runs n, (∀ s, s ≠ a → s ≠ b → s ≠ c → s ≠ d → y s = []) → ∑ s, w (y s) = (w (y a) + w (y b)) + (w (y c) + w (y d)) := fun y hy => by
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin n))) fun s _ hs => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs; rw [hy s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2, wn]]
    rw [Finset.sum_insert (by simp [ab, ac, ad]), Finset.sum_insert (by simp [bc, bd]), Finset.sum_insert (by simp [cd]), Finset.sum_singleton]; ring
  unfold by_
  rw [tot x ot, tot (mirrors a b c d x) fun s h1 h2 h3 h4 => by simp [mirrors, h1, h2, h3, h4, ot s h1 h2 h3 h4]]
  simp only [mirrors, if_true, ab.symm, ac.symm, ad.symm, bc.symm, bd.symm, cd.symm, if_false]
  rw [← add_div, ← add_div, law, law, ← mul_add, mul_div_mul_left _ _ (two_ne_zero)]

/-- **Any mix keeps them,** from all square to all number -/
theorem any_mix_keeps_them {v : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1) : Kept (by_ (n := n) (mix v)) := by
  obtain ⟨h1, h2, h3, h4⟩ := by_count (n := n) (mix_nonneg v0 v1) (mix_nil v) (fun m => by rw [mix_one]; exact one_pos)
  refine ⟨h1, h2, h3, fun x y e => ?_, h4, fun x => ?_, fun a b c d x => by_mirrors (mix_nil v) (fun l r => ?_) a b c d x⟩
  · have : ∀ s, mix v (x s) = mix v (y s) := fun s => by rw [mix, mix, (e s).length_eq, show comesTo (x s) = comesTo (y s) from ((e s).map val).sum_eq]
    funext o; simp only [by_, this]
  · funext o; simp [by_, mix, comesTo_turned, normSq_mul]
  · have law : ∀ z w : ℂ, normSq (z + w) + normSq (z + -w) = 2 * (normSq z + normSq w) := fun z w => by simp [normSq_apply]; ring
    simp only [mix, comesTo_two, comesTo_away, List.length_append, List.length_map]; push_cast; linear_combination (v / 2) * law (comesTo l) (comesTo r)

/-- **what the number is.** Two ways at one strip count `2 + 2v` when they agree and `2 - 2v` when they are opposite. The difference over the sum is `v`: how well fringes show -/
theorem how_well_fringes_show (v : ℝ) (m : Bool × Bool) :
    mix v [m, m] = 2 + 2 * v ∧ mix v [m, away m] = 2 - 2 * v ∧ (mix v [m, m] - mix v [m, away m]) / (mix v [m, m] + mix v [m, away m]) = v := by
  have a : mix v [m, m] = 2 + 2 * v := by obtain ⟨x, y⟩ := m; cases x <;> cases y <;> simp [mix, comesTo, val, normSq_apply] <;> ring
  have b : mix v [m, away m] = 2 - 2 * v := by obtain ⟨x, y⟩ := m; cases x <;> cases y <;> simp [mix, comesTo, val, away, turn, normSq_apply] <;> ring
  refine ⟨a, b, ?_⟩; rw [a, b]; field_simp; ring

/-- **Three are not enough.** With fewer than four strips no two mirrors stand side by side, and the fourth power of the sum keeps every one of the rules, the round too -/
theorem three_are_not_enough (few : n < 4) : ARecordStays (by_ (n := n) fun l => normSq (comesTo l) ^ 2) := by
  obtain ⟨h1, h2, h3, h4⟩ := by_count (n := n) (w := fun l => normSq (comesTo l) ^ 2) (fun l => by positivity) (by simp [comesTo]) (fun m => by rw [one_is]; norm_num)
  refine ⟨h1, h2, h3, fun x y e => ?_, h4, fun x => ?_, fun x => ?_, fun a b c d x ab ac ad bc bd cd => ?_⟩
  · funext o; simp only [by_, fun s => (e s).1]
  · funext o; simp [by_, comesTo_turned, normSq_mul]
  · have : ∀ l, comesTo (again l) = comesTo l := fun l => by
      unfold again; split_ifs with e
      · rw [e]
      · rw [comesTo_two, comesTo_cycle, add_zero]
    funext o; simp only [by_, this]
  · exfalso
    have := Finset.card_le_univ ({a, b, c, d} : Finset (Fin n))
    rw [Finset.card_insert_of_notMem (by simp [ab, ac, ad]), Finset.card_insert_of_notMem (by simp [bc, bd]), Finset.card_insert_of_notMem (by simp [cd]), Finset.card_singleton, Fintype.card_fin] at this; omega

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.Kept.one_number_is_left
#print axioms Minimal.Stages.Own.Kept.found_somewhere
#print axioms Minimal.Stages.Own.Kept.each_share_mixed
#print axioms Minimal.Stages.Own.Kept.one_round_settles_it
#print axioms Minimal.Stages.Own.any_mix_keeps_them
#print axioms Minimal.Stages.Own.how_well_fringes_show
#print axioms Minimal.Stages.Own.three_are_not_enough
