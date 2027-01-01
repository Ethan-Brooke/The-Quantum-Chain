/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import ProofWords

/-! Claim 1, and parts (a) and (b) of Claim 7, proved from the definitions of the formal statement. -/

set_option autoImplicit false
open Matrix Complex
namespace Paper50.Bridge

variable {n : ℕ}

theorem put_rel (c : System n) (a b : Fin n) (y : State) : (c.put a y).rel b = if b = a then y else c.rel b := by
  have key : ∀ r y : State, next^[phase (next^[phase y + phase r] (false, false)) + 3 * phase r] (false, false) = y := by decide
  unfold System.rel System.put
  simp only
  rw [Function.update_of_ne (Fin.succ_ne_zero a).symm]
  by_cases h : b = a
  · subst h; rw [Function.update_self, if_pos rfl]; exact key _ _
  · rw [Function.update_of_ne (fun e => h (Fin.succ_injective _ e)), if_neg h]

theorem step_free (c : System n) (h : c.records = ∅) (a : Fin n) :
    ((Op.step a).act c).records = ∅ ∧ ((Op.step a).act c).rel = Function.update c.rel a (next (c.rel a)) := by
  refine ⟨h, ?_⟩
  funext b
  have e : (Op.step a).act c = c.put a (next (c.rel a)) := by
    show c.put a _ = _; simp [h]
  rw [e, put_rel]
  by_cases k : b = a
  · subst k; simp
  · simp [k]

theorem steps_free (k : ℕ) (a : Fin n) (c : System n) (h : c.records = ∅) :
    (c.run (List.replicate k (.step a))).records = ∅ ∧ (c.run (List.replicate k (.step a))).rel = Function.update c.rel a (next^[k] (c.rel a)) := by
  induction k generalizing c with
  | zero => exact ⟨h, by simp [System.run]⟩
  | succ k ih =>
    obtain ⟨r, e⟩ := step_free c h a
    obtain ⟨r', e'⟩ := ih _ r
    refine ⟨r', ?_⟩
    show (((Op.step a).act c).run (List.replicate k (.step a))).rel = _
    rw [e', e]; simp

theorem run_append' (u v : List (Op n)) (c : System n) : c.run (u ++ v) = (c.run u).run v := List.foldl_append

theorem all_steps (k : Fin n → ℕ) (L : List (Fin n)) (nd : L.Nodup) (c : System n) (h : c.records = ∅) :
    (c.run (L.flatMap fun a => List.replicate (k a) (.step a))).records = ∅ ∧
      (c.run (L.flatMap fun a => List.replicate (k a) (.step a))).rel = fun a => if a ∈ L then next^[k a] (c.rel a) else c.rel a := by
  induction L generalizing c with
  | nil => exact ⟨h, by simp [System.run]⟩
  | cons b L ih =>
    obtain ⟨nb, nd'⟩ := List.nodup_cons.1 nd
    obtain ⟨r, e⟩ := steps_free (k b) b c h
    obtain ⟨r', e'⟩ := ih nd' _ r
    rw [List.flatMap_cons, run_append']
    refine ⟨r', ?_⟩
    rw [e', e]; funext a
    by_cases q : a = b
    · subst q; simp [nb]
    · simp [q]

/-- the value of a bit relative to the reference -/
def bit (c : System n) (o : Fin n × Bool) : Bool := if o.2 then (c.rel o.1).2 else (c.rel o.1).1

theorem query_rel (o : Fin n × Bool) (c : System n) : ((Op.query o.1 o.2).act c).rel = c.rel := by
  show (if bit c o = true then _ else _ : System n).rel = _; split_ifs <;> rfl
theorem query_records (o : Fin n × Bool) (c : System n) : ((Op.query o.1 o.2).act c).records = if bit c o then insert o c.records else c.records := by
  show (if bit c o = true then _ else _ : System n).records = _; split_ifs <;> rfl

theorem queries (L : List (Fin n × Bool)) (c : System n) :
    (c.run (L.map fun o => .query o.1 o.2)).records = c.records ∪ (L.toFinset.filter fun o => bit c o = true) := by
  induction L generalizing c with
  | nil => simp [System.run]
  | cons o L ih =>
    show (((Op.query o.1 o.2).act c).run (L.map fun o => .query o.1 o.2)).records = _
    have b : ∀ p, bit ((Op.query o.1 o.2).act c) p = bit c p := fun p => by unfold bit; rw [query_rel]
    rw [ih, query_records]; simp only [b]
    ext p
    by_cases h : bit c o = true
    · simp only [h, if_true, Finset.mem_union, Finset.mem_insert, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro ((rfl | q) | ⟨q, r⟩)
        · exact Or.inr ⟨Or.inl rfl, h⟩
        · exact Or.inl q
        · exact Or.inr ⟨Or.inr q, r⟩
      · rintro (q | ⟨rfl | q, r⟩)
        · exact Or.inl (Or.inr q)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨q, r⟩
    · simp only [h, Finset.mem_union, Finset.mem_filter, List.mem_toFinset, List.mem_cons]
      constructor
      · rintro (q | ⟨q, r⟩)
        · exact Or.inl q
        · exact Or.inr ⟨Or.inr q, r⟩
      · rintro (q | ⟨rfl | q, r⟩)
        · exact Or.inl q
        · exact absurd r h
        · exact Or.inr ⟨q, r⟩

theorem claim1 : Claim1_amplitudes := by
  intro n
  refine ⟨fun e => ⟨((List.finRange n).flatMap fun a => List.replicate (2 + 3 * phase (e a)) (.step a)) ++
    (Finset.univ : Finset (Fin n × Bool)).toList.map (fun o => .query o.1 o.2), fun c h => ?_⟩, fun e x => ?_, fun u => ⟨?_, fun x => ?_⟩⟩
  · obtain ⟨r, q⟩ := all_steps (fun a => 2 + 3 * phase (e a)) _ (List.nodup_finRange n) c h
    rw [run_append', queries, r, Finset.empty_union, Finset.toList_toFinset]
    have key : ∀ s t : State, ((if (next^[2 + 3 * phase s] t).1 then 1 else 0) + (if (next^[2 + 3 * phase s] t).2 then 1 else 0) : ℕ) =
        (if s.1 = t.1 then 1 else 0) + (if s.2 = t.2 then 1 else 0) := by decide
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_bool, ← key, add_comm]
    unfold bit
    simp only [q, List.mem_finRange, if_true]
    rfl
  · rw [overlap_is, Simple.score_is]; rfl
  · rw [matrix_is]; exact Simple.run_unitary _ _
  · rw [matrix_is, run_is]; exact Simple.run_is _ _ x

/-! ## The pointer -/

theorem swap_rel (c : System n) (a b : Fin n) (fa : ¬ c.Fixed a.succ) (fb : ¬ c.Fixed b.succ) :
    ((Op.swap a.succ b.succ).act c).rel = c.rel ∘ Equiv.swap a b ∧ ((Op.swap a.succ b.succ).act c).records = c.records := by
  have e : (Op.swap a.succ b.succ).act c = { c with strip := c.strip ∘ Equiv.swap a.succ b.succ } := by
    show (if _ then _ else _) = _; rw [if_neg (by rintro (h | h); exacts [fa h, fb h])]
  rw [e]
  refine ⟨funext fun x => ?_, rfl⟩
  have s0 : Equiv.swap a.succ b.succ (0 : Fin (n + 1)) = 0 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero a).symm (Fin.succ_ne_zero b).symm
  have ss : Equiv.swap a.succ b.succ x.succ = (Equiv.swap a b x).succ := by
    simp only [Equiv.swap_apply_def, Fin.succ_inj]; split_ifs <;> rfl
  show next^[phase (c.strip (Equiv.swap a.succ b.succ x.succ)) + 3 * phase (c.strip (Equiv.swap a.succ b.succ 0))] (false, false) = _
  rw [s0, ss]; rfl

variable {r : ℕ}

/-- after the first trigger -/
def Set (k : Fin r) (c : System (r + 1)) : Prop := c.records = {(k.succ, false)} ∧ (c.rel 0).1 = false ∧ ∀ j, j ≠ k → (c.rel j.succ).1 = false

theorem fixed_one {k : Fin r} {c : System (r + 1)} (h : c.records = {(k.succ, false)}) (a : Fin (r + 1)) : c.Fixed a.succ ↔ a = k.succ := by
  unfold System.Fixed; rw [h]; simp [Fin.succ_ne_zero]

theorem first (k : Fin r) (c : System (r + 1)) (h : Ready c) : Set k (c.run (trigger k)) := by
  obtain ⟨h0, hs, hk⟩ := h
  have nf : ∀ a, ¬ c.Fixed a := fun a => by unfold System.Fixed; rw [h0]; simp
  obtain ⟨e, r'⟩ := swap_rel c 0 k.succ (nf _) (nf _)
  show Set k ((Op.query k.succ false).act ((Op.swap (Fin.succ 0) k.succ.succ).act c))
  have b : bit ((Op.swap (Fin.succ 0) k.succ.succ).act c) (k.succ, false) = true := by
    unfold bit; rw [e]; simpa using hs
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · have := query_records (k.succ, false) ((Op.swap (Fin.succ 0) k.succ.succ).act c)
    rw [b, if_pos rfl, r', h0] at this; simpa using this
  · have := query_rel (k.succ, false) ((Op.swap (Fin.succ 0) k.succ.succ).act c)
    rw [this, e]; simpa using hk k
  · have := query_rel (k.succ, false) ((Op.swap (Fin.succ 0) k.succ.succ).act c)
    rw [this, e]
    show (c.rel (Equiv.swap 0 k.succ j.succ)).1 = false
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) fun q => hj (Fin.succ_injective _ q)]; exact hk j

theorem later (k j : Fin r) (c : System (r + 1)) (h : Set k c) : Set k (c.run (trigger j)) := by
  obtain ⟨h0, hs, hk⟩ := h
  show Set k ((Op.query j.succ false).act ((Op.swap (Fin.succ 0) j.succ.succ).act c))
  by_cases jk : j = k
  · subst jk
    have e : (Op.swap (Fin.succ 0) j.succ.succ).act c = c := by
      show (if _ then _ else _) = _; rw [if_pos (Or.inr ((fixed_one h0 _).2 rfl))]
    rw [e]
    have q1 := query_records (j.succ, false) c
    have q2 := query_rel (j.succ, false) c
    refine ⟨?_, by rw [q2]; exact hs, fun i hi => by rw [q2]; exact hk i hi⟩
    rw [q1, h0]; split_ifs <;> simp
  · obtain ⟨e, r'⟩ := swap_rel c 0 j.succ (fun q => absurd ((fixed_one h0 _).1 q) (Fin.succ_ne_zero k).symm) (fun q => jk (Fin.succ_injective _ ((fixed_one h0 _).1 q)))
    have b : bit ((Op.swap (Fin.succ 0) j.succ.succ).act c) (j.succ, false) = false := by
      unfold bit; rw [e]; simpa using hs
    have q1 := query_records (j.succ, false) ((Op.swap (Fin.succ 0) j.succ.succ).act c)
    have q2 := query_rel (j.succ, false) ((Op.swap (Fin.succ 0) j.succ.succ).act c)
    refine ⟨by rw [q1, b, r', h0]; simp, ?_, fun i hi => ?_⟩
    · rw [q2, e]; simpa using hk j jk
    · rw [q2, e]
      show (c.rel (Equiv.swap 0 j.succ i.succ)).1 = false
      by_cases ij : i = j
      · subst ij; simpa using hs
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i) fun q => ij (Fin.succ_injective _ q)]; exact hk i hi

theorem pointer (c : System (r + 1)) (h : Ready c) (k : Fin r) (rest : List (Fin r)) :
    (c.run ((k :: rest).flatMap trigger)).records = {(k.succ, false)} := by
  have go : ∀ (rest : List (Fin r)) (c : System (r + 1)), Set k c → Set k (c.run (rest.flatMap trigger)) := by
    intro rest
    induction rest with
    | nil => exact fun c h => h
    | cons j rest ih => intro c h; rw [List.flatMap_cons, run_append']; exact ih _ (later k j c h)
  rw [List.flatMap_cons, run_append']; exact (go rest _ (first k c h)).1

theorem any_series (c : System (r + 1)) (h : Ready c) (s : ℕ → Fin r) : ∃ order : ℕ → List (Fin r),
    ∀ j, (order j).Perm (List.finRange r) ∧ (c.run ((order j).flatMap trigger)).records = {((s j).succ, false)} :=
  ⟨fun j => s j :: (List.finRange r).erase (s j), fun _ => ⟨(List.perm_cons_erase (List.mem_finRange _)).symm, pointer c h _ _⟩⟩

/-- and there is a ready pointer, for every number of slots -/
theorem ready_is_possible (r : ℕ) : ∃ c : System (r + 1), Ready c :=
  ⟨⟨fun a => if a = Fin.succ 0 then (true, false) else (false, false), ∅⟩, rfl, by
    show (next^[phase (if (Fin.succ 0 : Fin (r + 2)) = Fin.succ 0 then (true, false) else (false, false)) + 3 * phase (if (0 : Fin (r + 2)) = Fin.succ 0 then (true, false) else (false, false))] (false, false)).1 = true
    rw [if_pos rfl, if_neg (Fin.succ_ne_zero _).symm]; rfl, fun k => by
    show (next^[phase (if (k.succ.succ : Fin (r + 2)) = Fin.succ 0 then (true, false) else (false, false)) + 3 * phase (if (0 : Fin (r + 2)) = Fin.succ 0 then (true, false) else (false, false))] (false, false)).1 = false
    rw [if_neg (fun q => Fin.succ_ne_zero k (Fin.succ_injective _ q)), if_neg (Fin.succ_ne_zero _).symm]; rfl⟩

end Paper50.Bridge
