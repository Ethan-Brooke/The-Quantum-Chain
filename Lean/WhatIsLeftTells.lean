/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import TheShareOfAPage
import ProofOfClaim8

/-!
# When two drawings are equal

Equal rows have equal amplitudes at each strip with each page. The converse needs one further condition, because a row
also records at which strips a page has a way at all. If two rows have equal amplitudes and have ways at the same strips
with the same pages, then they are equal after each way has been taken together with its successor
(`one_when_doubled`).

* `ops F`: a list of operations of Paper 50, written as a coherent sum, with its effect on amplitudes (`tally_ops`) and
  on the presence of ways (`there_ops`).
* `ask_ops`: if all ways at the strip `d` after an operation come from the strip `c`, then a question at `c` before the
  operation and a question at `d` after it give the same drawing.
* `mixF U`: an operation that leaves all amplitudes unchanged and produces ways at every strip of `U` for each page that
  has a way at one of them.
-/

set_option autoImplicit false

open Matrix Complex

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several ids asks)
open Minimal.Stages.Own (Doing sums pattern num allOf G NothingLost)
open Classical

variable {n m : ℕ}

/-- There is a way at the strip `c` with the page `Z`. -/
def There (r : Row n) (Z : Finset ℕ) (c : Fin n) : Prop := ∃ w ∈ r, w.yes = Z ∧ w.strip = c

theorem there_count {r : Row n} {Z : Finset ℕ} {c : Fin n} {st : State} (h : r.count ⟨Z, c, st⟩ ≠ 0) : There r Z c :=
  ⟨_, List.count_pos_iff.1 (Nat.pos_of_ne_zero h), rfl, rfl⟩
theorem not_there_count {r : Row n} {Z : Finset ℕ} {c : Fin n} (h : ¬ There r Z c) (st : State) : r.count ⟨Z, c, st⟩ = 0 := by
  by_contra k; exact h (there_count k)

/-! ## Full rounds -/

def roundAt (k : Finset ℕ × Fin n) : Row n := round4.map fun s => ⟨k.1, k.2, s⟩

theorem count_round_at (k : Finset ℕ × Fin n) (Z : Finset ℕ) (c : Fin n) (st : State) :
    (roundAt k).count ⟨Z, c, st⟩ = if k = (Z, c) then 1 else 0 := by
  obtain ⟨Y, d⟩ := k
  by_cases h : (Y, d) = (Z, c)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rcases st with ⟨_ | _, _ | _⟩ <;> simp [roundAt, round4]
  · rw [if_neg h, List.count_eq_zero]
    intro q
    obtain ⟨s, -, e⟩ := List.mem_map.1 q
    exact h (Prod.ext (congrArg Way.yes e) (congrArg Way.strip e))

theorem absorb_many {a : Row n} : ∀ l : List (Finset ℕ × Fin n), (∀ k ∈ l, There a k.1 k.2) → Calc (a ++ l.flatMap roundAt) a
  | [], _ => by rw [List.flatMap_nil, List.append_nil]; exact .refl _
  | k :: l, h => by
    obtain ⟨w, hw, e1, e2⟩ := h k List.mem_cons_self
    have p : (a ++ (k :: l).flatMap roundAt).Perm ((a ++ l.flatMap roundAt) ++ round4.map fun s => ⟨w.yes, w.strip, s⟩) := by
      rw [List.flatMap_cons, e1, e2, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    exact (Calc.of_perm p).trans ((absorb (List.mem_append_left _ hw)).trans (absorb_many l fun k hk => h k (List.mem_cons_of_mem _ hk)))

theorem count_many (l : List (Finset ℕ × Fin n)) (Z : Finset ℕ) (c : Fin n) (st : State) : (l.flatMap roundAt).count ⟨Z, c, st⟩ = l.count (Z, c) := by
  induction l with
  | nil => simp
  | cons k l ih => rw [List.flatMap_cons, List.count_append, ih, count_round_at, List.count_cons, add_comm]; simp [beq_iff_eq]

theorem count_repeat (K : List (Finset ℕ × Fin n)) (nd : K.Nodup) (p : Finset ℕ × Fin n → ℕ) (k : Finset ℕ × Fin n) :
    (K.flatMap fun k => List.replicate (p k) k).count k = if k ∈ K then p k else 0 := by
  induction K with
  | nil => simp
  | cons a K ih =>
    rw [List.flatMap_cons, List.count_append, ih (List.nodup_cons.1 nd).2, List.count_replicate]
    have na := (List.nodup_cons.1 nd).1
    by_cases h : a = k
    · subst h; simp [na]
    · simp [h, Ne.symm h]

/-- Two rows that agree up to full rounds at places where ways are present are equal in the calculus. -/
theorem calc_of_counts {a b : Row n} (p q : Finset ℕ × Fin n → ℕ) (hp : ∀ k, p k ≠ 0 → There a k.1 k.2) (hq : ∀ k, q k ≠ 0 → There b k.1 k.2)
    (h : ∀ Z c st, a.count ⟨Z, c, st⟩ + p (Z, c) = b.count ⟨Z, c, st⟩ + q (Z, c)) : Calc a b := by
  let K : List (Finset ℕ × Fin n) := ((a ++ b).map fun w => (w.yes, w.strip)).dedup
  have mem : ∀ {r : Row n} {k : Finset ℕ × Fin n}, (r = a ∨ r = b) → There r k.1 k.2 → k ∈ K := fun {r k} e ⟨w, hw, e1, e2⟩ => by
    refine List.mem_dedup.2 (List.mem_map.2 ⟨w, ?_, Prod.ext e1 e2⟩)
    rcases e with rfl | rfl
    · exact List.mem_append_left _ hw
    · exact List.mem_append_right _ hw
  have cut : ∀ (p : Finset ℕ × Fin n → ℕ) (r : Row n), (r = a ∨ r = b) → (∀ k, p k ≠ 0 → There r k.1 k.2) → ∀ k, (if k ∈ K then p k else 0) = p k := fun p r e hp k => by
    split_ifs with hk
    · rfl
    · by_contra no; exact hk (mem e (hp k (Ne.symm no)))
  have rep : ∀ (p : Finset ℕ × Fin n → ℕ) (r : Row n), (∀ k, p k ≠ 0 → There r k.1 k.2) → Calc (r ++ (K.flatMap fun k => List.replicate (p k) k).flatMap roundAt) r := fun p r hp =>
    absorb_many _ fun k hk => by
      obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hk
      obtain ⟨p0, rfl⟩ := List.mem_replicate.1 hj
      exact hp _ p0
  have nd : K.Nodup := List.nodup_dedup _
  refine (rep p a hp).symm.trans (.trans (.of_perm ?_) (rep q b hq))
  rw [List.perm_iff_count]
  rintro ⟨Z, c, st⟩
  rw [List.count_append, List.count_append, count_many, count_many, count_repeat K nd, count_repeat K nd, cut p a (.inl rfl) hp, cut q b (.inr rfl) hq]
  exact h Z c st

theorem next_inj : Function.Injective (Way.next (n := n)) := fun v w h => by
  obtain ⟨Y, c, s, t⟩ := v; obtain ⟨Z, d, s', t'⟩ := w
  simp only [Way.next, Paper50.next, Way.mk.injEq, Prod.mk.injEq] at h ⊢
  obtain ⟨rfl, rfl, h1, h2⟩ := h
  exact ⟨rfl, rfl, h2, by simpa using h1⟩

/-- The amplitude at a strip with a given page as a Gaussian integer, up to the common factor `1 + i`. -/
def left_over (r : Row n) (Y : Finset ℕ) (c : Fin n) : G :=
  ⟨(r.count ⟨Y, c, (true, true)⟩ : ℤ) - r.count ⟨Y, c, (false, false)⟩, (r.count ⟨Y, c, (false, true)⟩ : ℤ) - r.count ⟨Y, c, (true, false)⟩⟩
theorem left_over_is (r : Row n) (Y : Finset ℕ) (c : Fin n) : tally r Y c = (1 + I) * num (left_over r Y c) := by
  rw [tally_counts]; simp only [left_over, num]; push_cast
  linear_combination (-((r.count ⟨Y, c, (false, true)⟩ : ℂ) - r.count ⟨Y, c, (true, false)⟩)) * I_mul_I

theorem num_inj {v w : G} (h : num v = num w) : v = w := by
  have a := congrArg Complex.re h
  have b := congrArg Complex.im h
  have a' : (v.re : ℝ) = w.re := by simpa [num] using a
  have b' : (v.im : ℝ) = w.im := by simpa [num] using b
  exact Zsqrtd.ext (Int.cast_injective a') (Int.cast_injective b')
theorem one_I : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h

/-- **Two rows with equal amplitudes, and with ways at the same strips for the same pages, are equal after each way is
taken together with its successor.** -/
theorem one_when_doubled {a b : Row n} (t : ∀ Z c, tally a Z c = tally b Z c) (h : ∀ Z c, There a Z c ↔ There b Z c) :
    Calc (a ++ a.map Way.next) (b ++ b.map Way.next) := by
  have cn : ∀ (r : Row n) Z c st, (r ++ r.map Way.next).count ⟨Z, c, Paper50.next st⟩ = r.count ⟨Z, c, Paper50.next st⟩ + r.count ⟨Z, c, st⟩ := fun r Z c st => by
    rw [List.count_append, show (⟨Z, c, Paper50.next st⟩ : Way n) = Way.next ⟨Z, c, st⟩ from rfl, List.count_map_of_injective _ _ next_inj]
  let e : Finset ℕ × Fin n → ℤ := fun k =>
    ((a.count ⟨k.1, k.2, (true, true)⟩ : ℤ) - b.count ⟨k.1, k.2, (true, true)⟩) + ((a.count ⟨k.1, k.2, (false, true)⟩ : ℤ) - b.count ⟨k.1, k.2, (false, true)⟩)
  have td : ∀ {k}, e k ≠ 0 → There a k.1 k.2 ∧ There b k.1 k.2 := fun {k} ne => by
    by_cases ta : There a k.1 k.2
    · exact ⟨ta, (h _ _).1 ta⟩
    · exfalso
      have tb := fun x => ta ((h _ _).2 x)
      apply ne; simp only [e, not_there_count ta, not_there_count tb]; simp
  have lift : ∀ {r : Row n} {Z c}, There r Z c → There (r ++ r.map Way.next) Z c := fun {r Z c} ⟨w, hw, x⟩ => ⟨w, List.mem_append_left _ hw, x⟩
  refine calc_of_counts (fun k => (-e k).toNat) (fun k => (e k).toNat) (fun k hk => lift (td (k := k) fun z => by rw [z] at hk; exact hk rfl).1)
    (fun k hk => lift (td (k := k) fun z => by rw [z] at hk; exact hk rfl).2) fun Z c st => ?_
  have same : left_over a Z c = left_over b Z c := num_inj (mul_left_cancel₀ one_I (by rw [← left_over_is, ← left_over_is, t]))
  have re := congrArg Zsqrtd.re same
  have im := congrArg Zsqrtd.im same
  simp only [left_over] at re im
  have c0 := cn a Z c (true, false); have c1 := cn a Z c (true, true); have c2 := cn a Z c (false, true); have c3 := cn a Z c (false, false)
  have d0 := cn b Z c (true, false); have d1 := cn b Z c (true, true); have d2 := cn b Z c (false, true); have d3 := cn b Z c (false, false)
  simp only [Paper50.next, Bool.not_true, Bool.not_false] at c0 c1 c2 c3 d0 d1 d2 d3
  have ee : e (Z, c) = ((a.count ⟨Z, c, (true, true)⟩ : ℤ) - b.count ⟨Z, c, (true, true)⟩) + ((a.count ⟨Z, c, (false, true)⟩ : ℤ) - b.count ⟨Z, c, (false, true)⟩) := rfl
  rcases st with ⟨_ | _, _ | _⟩
  · rw [c2, d2]; omega
  · rw [c1, d1]; omega
  · rw [c3, d3]; omega
  · rw [c0, d0]; omega

/-! ## Lists of operations as coherent sums -/

noncomputable def ops (F : List (Doing n)) : CoherentSum n := F.map fun P => (Eighth.process_of P).choose
theorem ops_agree : ∀ F : List (Doing n), Eighth.Agree (ops F) F
  | [] => Eighth.agree_nil
  | P :: F => Eighth.agree_cons (Eighth.process_of P).choose_spec (ops_agree F)
theorem ops_ne {F : List (Doing n)} (ne : F ≠ []) : ops F ≠ [] := by simpa [ops] using ne

theorem tally_goes (u : Process n) : ∀ (r : Row n) (Y : Finset ℕ), tally (r.map (goes u)) Y = Paper50.matrix u *ᵥ tally r Y := by
  induction u with
  | nil =>
    intro r Y
    have : r.map (goes []) = r := List.map_id _
    rw [this]; simp [Paper50.matrix]
  | cons s u ih =>
    intro r Y
    have e : Paper50.matrix (s :: u) = Paper50.matrix u * s.matrix := by simp [Paper50.matrix]
    have g : r.map (goes (s :: u)) = (r.map (moveWay s)).map (goes u) := by rw [List.map_map]; rfl
    rw [g, ih, tally_move, e, Matrix.mulVec_mulVec]

theorem goes_yes (u : Process n) : ∀ w : Way n, (goes u w).yes = w.yes := by
  induction u with
  | nil => exact fun _ => rfl
  | cons s u ih =>
    intro w
    refine (ih (moveWay s w)).trans ?_
    cases s with
    | step a => simp only [moveWay]; split_ifs <;> rfl
    | swap a b => rfl

theorem z_ne (s : State) : z s ≠ 0 := by
  rcases s with ⟨_ | _, _ | _⟩ <;> simp [z, Complex.ext_iff]

theorem step_z (s : State) : z (Paper50.next s) = I * z s := by
  rcases s with ⟨_ | _, _ | _⟩ <;> simp [Paper50.next, z, Complex.ext_iff]

theorem goes_from {u : Process n} {P : Doing n} (h : Eighth.Same u P) (w : Way n) : P.src (goes u w).strip = w.strip := by
  have t := congrFun (tally_goes u [w] w.yes) (goes u w).strip
  rw [List.map_cons, List.map_nil, tally_cons, if_pos ⟨goes_yes u w, rfl⟩] at t
  by_contra no
  apply z_ne (goes u w).set
  have e0 : tally ([] : Row n) w.yes (goes u w).strip = 0 := rfl
  rw [e0, add_zero] at t
  rw [t, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [h.2]
  split_ifs with q
  · rw [tally_cons, if_neg (by rintro ⟨-, x⟩; exact no (q ▸ x.symm)), show tally ([] : Row n) w.yes b = 0 from rfl]; ring
  · ring

theorem in_several {p : Act n} : ∀ {S : CoherentSum n}, S ≠ [] → ∀ w, w ∈ draw (several p S) ↔ ∃ u ∈ S, ∃ v ∈ draw p, goes u v = w
  | [], ne, _ => absurd rfl ne
  | [u], _, w => by rw [several, draw_way]; simp
  | u :: v :: S, _, w => by
    rw [several, draw, List.mem_append, draw_way, in_several (List.cons_ne_nil v S), List.mem_map]
    constructor
    · rintro (⟨x, hx, e⟩ | ⟨y, hy, x, hx, e⟩)
      · exact ⟨u, List.mem_cons_self, x, hx, e⟩
      · exact ⟨y, List.mem_cons_of_mem _ hy, x, hx, e⟩
    · rintro ⟨y, hy, x, hx, e⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact .inl ⟨x, hx, e⟩
      · exact .inr ⟨y, hy, x, hx, e⟩

theorem tally_ops {F : List (Doing n)} (ne : F ≠ []) (p : Act n) (Y : Finset ℕ) : tally (draw (several p (ops F))) Y = sums F (tally (draw p) Y) := by
  rw [tally_several _ (ops_ne ne), (ops_agree F).mat]

theorem there_ops {F : List (Doing n)} (ne : F ≠ []) (p : Act n) (Z : Finset ℕ) (c : Fin n) :
    There (draw (several p (ops F))) Z c ↔ ∃ P ∈ F, There (draw p) Z (P.src c) := by
  constructor
  · rintro ⟨w, hw, rfl, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := (in_several (ops_ne ne) w).1 hw
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hu
    exact ⟨P, hP, v, hv, (goes_yes _ v).symm, (goes_from (Eighth.process_of P).choose_spec v).symm⟩
  · rintro ⟨P, hP, v, hv, e, s⟩
    refine ⟨goes (Eighth.process_of P).choose v, (in_several (ops_ne ne) _).2 ⟨_, List.mem_map.2 ⟨P, hP, rfl⟩, v, hv, rfl⟩, (goes_yes _ v).trans e, ?_⟩
    have := goes_from (Eighth.process_of P).choose_spec v
    exact P.src.injective (this.trans s)

theorem ask_several {k : ℕ} {c d : Fin n} {p : Act n} : ∀ {S : CoherentSum n}, S ≠ [] → (∀ u ∈ S, ∀ w, (goes u w).strip = d ↔ w.strip = c) →
    draw (several (p.ask k c) S) = (draw (several p S)).map (askWay k d)
  | [], ne, _ => absurd rfl ne
  | [u], _, h => by
    rw [several, several, draw_way, draw_way, draw, List.map_map, List.map_map]
    refine List.map_congr_left fun w _ => ask_goes (h u (by simp) w)
  | u :: v :: S, _, h => by
    rw [several, several, draw, draw, List.map_append, ask_several (List.cons_ne_nil v S) fun x hx => h x (List.mem_cons_of_mem _ hx), draw_way, draw_way, draw, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun w _ => ask_goes (h u (by simp) w)
where
  ask_goes {u : Process n} {w : Way n} (h : (goes u w).strip = d ↔ w.strip = c) : goes u (askWay k c w) = askWay k d (goes u w) := by
    have g : ∀ (u : Process n) (Y : Finset ℕ) (w : Way n), goes u { w with yes := Y } = { goes u w with yes := Y } := fun u => by
      induction u with
      | nil => exact fun _ _ => rfl
      | cons s u ih =>
        intro Y w
        have m : moveWay s { w with yes := Y } = { moveWay s w with yes := Y } := by
          cases s with
          | step a => simp only [moveWay]; split_ifs <;> rfl
          | swap a b => rfl
        show goes u (moveWay s { w with yes := Y }) = _
        rw [m, ih]; rfl
    by_cases q : w.strip = c
    · rw [askWay, if_pos q, askWay, if_pos (h.2 q), g, goes_yes]
    · rw [askWay, if_neg q, askWay, if_neg (fun x => q (h.1 x))]

/-- If all ways at `d` after the operation come from `c`, the question can be put before or after it. -/
theorem ask_ops {F : List (Doing n)} (ne : F ≠ []) {c d : Fin n} (h : ∀ P ∈ F, P.src d = c) (p : Act n) (k : ℕ) :
    draw (several (p.ask k c) (ops F)) = draw ((several p (ops F)).ask k d) :=
  ask_several (ops_ne ne) fun u hu w => by
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hu
    have := goes_from (Eighth.process_of P).choose_spec w
    rw [← this, ← h P hP]
    exact P.src.injective.eq_iff.symm

/-! ## Two operations that are used -/

theorem free_of_same {F : List (Doing n)} {N : ℕ} (N0 : 0 < N) (h : ∀ z, sums (F.map Doing.back) (sums F z) = fun s => (N : ℂ) * z s) : (ops F).NoLoss := by
  refine ⟨N, N0, ?_⟩
  have a := ops_agree F
  have : ∀ z, ((ops F).matrixᴴ * (ops F).matrix) *ᵥ z = ((N : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ z := fun z => by
    rw [← Matrix.mulVec_mulVec, a.mat, a.back, h, Matrix.smul_mulVec, Matrix.one_mulVec]; rfl
  exact Matrix.toLin'.injective (LinearMap.ext fun z => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply]; exact this z)

/-- This operation leaves all amplitudes unchanged, and it produces ways at every strip of `U` for each page that has
a way at one of them. -/
def mixF (U : Finset (Fin n)) : List (Doing n) :=
  ⟨1, fun _ => 0⟩ :: (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => if i ∈ U ∧ j ∈ U then [⟨Equiv.swap i j, fun _ => 0⟩, ⟨Equiv.swap i j, fun _ => 2⟩] else []

theorem mixF_ne (U : Finset (Fin n)) : mixF U ≠ [] := by simp [mixF]
theorem mixF_mem {U : Finset (Fin n)} {P : Doing n} (h : P ∈ mixF U) : P.src = 1 ∨ ∃ i ∈ U, ∃ j ∈ U, P.src = Equiv.swap i j := by
  rcases List.mem_cons.1 h with rfl | h
  · exact .inl rfl
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h
    obtain ⟨i, j, h⟩ := h
    split_ifs at h with q
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      exact .inr ⟨i, q.1, j, q.2, by rcases h with rfl | rfl <;> rfl⟩
    · simp at h
theorem mixF_swap {U : Finset (Fin n)} {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U) : (⟨Equiv.swap i j, fun _ => 0⟩ : Doing n) ∈ mixF U := by
  refine List.mem_cons_of_mem _ ?_
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨i, j, by rw [if_pos ⟨hi, hj⟩]; simp⟩
theorem mixF_sums (U : Finset (Fin n)) (z : Fin n → ℂ) : sums (mixF U) z = z := by
  funext s
  have : sums ((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => if i ∈ U ∧ j ∈ U then [⟨Equiv.swap i j, fun _ => 0⟩, ⟨Equiv.swap i j, fun _ => 2⟩] else ([] : List (Doing n))) z s = 0 := by
    rw [Minimal.Stages.Own.sums_flatMap]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rw [Minimal.Stages.Own.sums_flatMap]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    split_ifs <;> simp [sums]
  simp only [sums, mixF, List.map_cons, List.sum_cons] at this ⊢
  rw [this]; simp
theorem mixF_free (U : Finset (Fin n)) : (ops (mixF U)).NoLoss := by
  have a := ops_agree (mixF U)
  have m : (ops (mixF U)).matrix = 1 := Matrix.toLin'.injective (LinearMap.ext fun z => by
    simpa [Matrix.toLin'_apply] using (a.mat z).trans (mixF_sums U z))
  exact ⟨1, one_pos, by rw [m]; simp⟩

/-- Each way, together with its successor. -/
def twiceF (n : ℕ) : List (Doing n) := [⟨1, fun _ => 0⟩, ⟨1, fun _ => 1⟩]
theorem twiceF_free : (ops (twiceF n)).NoLoss := by
  have a := ops_agree (twiceF n)
  have m : (ops (twiceF n)).matrix = (1 + I) • 1 := Matrix.toLin'.injective (LinearMap.ext fun z => by
    have : sums (twiceF n) z = (1 + I) • z := by funext s; simp [sums, twiceF]; ring
    simpa [Matrix.toLin'_apply, Matrix.smul_mulVec] using (a.mat z).trans this)
  refine ⟨2, two_pos, ?_⟩
  rw [m, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  congr 1
  simp [Complex.ext_iff]; norm_num

theorem draw_twice (p : Act n) : draw (several p (ops (twiceF n))) = draw p ++ (draw p).map Way.next := by
  have e : ops (twiceF n) = [(Eighth.process_of (⟨1, fun _ => 0⟩ : Doing n)).choose, (Eighth.process_of (⟨1, fun _ => 1⟩ : Doing n)).choose] := rfl
  have g : ∀ (k : ℕ) (w : Way n), goes (Eighth.process_of (⟨1, fun _ => k⟩ : Doing n)).choose w = { w with set := Paper50.next^[k] w.set } := fun k w => by
    have s := (Eighth.process_of (⟨1, fun _ => k⟩ : Doing n)).choose_spec
    set u := (Eighth.process_of (⟨1, fun _ => k⟩ : Doing n)).choose
    have h1 : (goes u w).strip = w.strip := goes_from s w
    have t := congrFun (tally_goes u [w] w.yes) w.strip
    have e0 : tally ([] : Row n) w.yes w.strip = 0 := rfl
    rw [List.map_cons, List.map_nil, tally_cons, if_pos ⟨goes_yes u w, h1⟩, e0, add_zero, Matrix.mulVec, dotProduct, Finset.sum_eq_single w.strip, s.2, if_pos (show w.strip = (1 : Equiv.Perm (Fin n)) w.strip from rfl),
      tally_cons, if_pos ⟨rfl, rfl⟩, e0, add_zero] at t
    · have zn : ∀ (j : ℕ) (x : State), z (Paper50.next^[j] x) = I ^ j * z x := fun j => by
        induction j with
        | zero => intro x; simp
        | succ j ih => intro x; rw [Function.iterate_succ_apply', step_z, ih, pow_succ']; ring
      have zi : ∀ x y : State, z x = z y → x = y := by
        rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩ h <;> first | rfl | (exfalso; simp [z, Complex.ext_iff] at h; try norm_num at h)
      exact Way.ext (goes_yes u w) h1 (zi _ _ (t.trans (zn k w.set).symm))
    · intro b _ hb; rw [s.2, if_neg (show ¬ b = (1 : Equiv.Perm (Fin n)) w.strip from hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [e, several, several, draw, draw_way, draw_way]
  congr 1
  · exact (List.map_congr_left fun w _ => g 0 w).trans (List.map_id _)
  · exact List.map_congr_left fun w _ => g 1 w

end Paper50.InMarks

open Paper50.InMarks in
#print axioms draw_twice
open Paper50.InMarks in
#print axioms one_when_doubled
