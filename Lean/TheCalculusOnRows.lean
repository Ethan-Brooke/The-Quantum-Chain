/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import OneDrawing

/-!
# The calculus on rows

A course is drawn as a row of ways. Each way has a strip, a setting and the answers written on it. A move, a further
strip and a question act on each way of the row. Several alternatives are drawn side by side. The calculus on rows
(`Calc` in `TheFoundation.lean`) has three rules: ways side by side have no order, a full round beside a way that is
present can be added or removed, and equals may be substituted for equals.

* `every_rule_is_calculated`: each rule of `OneDrawing.lean` is a calculation on rows. None of them is assumed.
* `tally`: the amplitude that remains at a strip with a given page. Equal rows have equal amplitudes (`tally_calc`).
* `amount` and `total`: the sum of the squared moduli for one page, and the sum over all pages. A lossless operation
  multiplies all amounts by the same number. A question divides the amount of a page between its two answers and leaves
  the total unchanged (`amount_several`, `amount_ask`, `total_ask`).
* `Left`: a course has a nonzero total. Operations and questions neither create nor destroy this property.
-/

set_option autoImplicit false

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks

open Paper50.OneDrawing (Act way several One ids Touches)

variable {n : ℕ}

/-! ## Each rule is a calculation -/

theorem Calc.of_perm {a b : Row n} (h : a.Perm b) : Calc a b := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => exact .side (.refl [x]) ih
  | swap x y l => exact .side (.order [y] [x]) (.refl l)
  | trans _ _ a b => exact a.trans b

theorem Calc.map {m : ℕ} (f : Way n → Way m) (hf : ∀ w, f w.next = (f w).next) {a b : Row n} (h : Calc a b) :
    Calc (a.map f) (b.map f) := by
  induction h with
  | refl a => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | side _ _ a b => rw [List.map_append, List.map_append]; exact .side a b
  | order a b => rw [List.map_append, List.map_append]; exact .order _ _
  | crossing w => simp only [List.map_cons, List.map_nil, hf]; exact .crossing _

theorem moveWay_next (m : Move n) (w : Way n) : moveWay m w.next = (moveWay m w).next := by
  cases m with
  | step a =>
    by_cases h : w.strip = a
    · simp [moveWay, Way.next, h]
    · simp [moveWay, Way.next, h]
  | swap a b => rfl

theorem askWay_next (i : ℕ) (c : Fin n) (w : Way n) : askWay i c w.next = (askWay i c w).next := by
  by_cases h : w.strip = c
  · simp [askWay, Way.next, h]
  · simp [askWay, Way.next, h]

/-- A way at some setting, together with the same way in all four settings in any order, equals the way alone. -/
theorem whole_round (Y : Finset ℕ) (a : Fin n) (s : State) :
    Calc [⟨Y, a, s⟩, ⟨Y, a, (true, true)⟩, ⟨Y, a, (false, true)⟩, ⟨Y, a, (false, false)⟩, ⟨Y, a, (true, false)⟩]
      [(⟨Y, a, s⟩ : Way n)] := by
  have p : [s, (true, true), (false, true), (false, false), (true, false)].Perm
      [s, Paper50.next s, Paper50.next (Paper50.next s), Paper50.next (Paper50.next (Paper50.next s)), s] := by
    revert s; decide
  exact (Calc.of_perm (p.map fun s => (⟨Y, a, s⟩ : Way n))).trans (.crossing ⟨Y, a, s⟩)

theorem flatMap_one {α β : Type*} [DecidableEq α] (X : List β) (a : α) : ∀ l : List α, l.Nodup → a ∈ l →
    (l.flatMap fun c => if c = a then X else []) = X := by
  intro l
  induction l with
  | nil => intro _ h; exact absurd h (by simp)
  | cons b l ih =>
    intro hn h
    have nb := List.nodup_cons.1 hn
    by_cases q : b = a
    · subst q
      have : (l.flatMap fun c => if c = b then X else []) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro c hc; rw [if_neg]; rintro rfl; exact nb.1 hc
      rw [List.flatMap_cons, this, if_pos rfl, List.append_nil]
    · rw [List.flatMap_cons, if_neg q, List.nil_append]
      exact ih nb.2 ((List.mem_cons.1 h).resolve_left (Ne.symm q))

theorem row_together (M M' : Moments n) : (row M ++ row M').Perm (row fun a => M a ++ M' a) := by
  have := List.flatMap_append_perm (List.finRange n) (fun c => (M c).map fun s => (⟨∅, c, s⟩ : Way n))
    (fun c => (M' c).map fun s => (⟨∅, c, s⟩ : Way n))
  simpa [row, List.map_append] using this

theorem row_one (a : Fin n) (L : List State) :
    row (fun c => if c = a then L else []) = L.map fun s => (⟨∅, a, s⟩ : Way n) := by
  have e : (fun c : Fin n => ((if c = a then L else []).map fun s => (⟨∅, c, s⟩ : Way n)))
      = fun c => if c = a then L.map fun s => (⟨∅, a, s⟩ : Way n) else [] := by
    funext c; by_cases h : c = a
    · subst h; simp
    · simp [h]
  rw [row, e]; exact flatMap_one _ a _ (List.nodup_finRange n) (List.mem_finRange a)

theorem row_move (M : Moments n) (m : Move n) : ((row M).map (moveWay m)).Perm (row (m.onMoments M)) := by
  cases m with
  | step a =>
    apply List.Perm.of_eq
    simp only [row, List.map_flatMap, List.map_map]
    refine congrArg (fun F => List.flatMap F (List.finRange n)) (funext fun c => ?_)
    by_cases h : c = a
    · have e : (moveWay (.step a) ∘ fun s => (⟨∅, c, s⟩ : Way n)) = fun s => ⟨∅, c, next s⟩ :=
        funext fun s => by simp [moveWay, h]
      subst h
      rw [e, Move.onMoments, Function.update_self, List.map_map]; rfl
    · have e : (moveWay (.step a) ∘ fun s => (⟨∅, c, s⟩ : Way n)) = fun s => ⟨∅, c, s⟩ :=
        funext fun s => by simp [moveWay, h]
      rw [e, Move.onMoments, Function.update_of_ne h]
  | swap a b =>
    have p := (Equiv.Perm.map_finRange_perm (Equiv.swap a b)).flatMap_right
      (fun c => (M (Equiv.swap a b c)).map fun s => (⟨∅, c, s⟩ : Way n))
    rw [List.flatMap_map] at p
    simp only [Equiv.swap_apply_self] at p
    simp only [row, List.map_flatMap, List.map_map]
    exact p

theorem row_room (M : Moments n) (b : Fin (n + 1)) :
    ((row M).map (roomWay b)).Perm (row (b.insertNth (α := fun _ => List State) [] M)) := by
  have p : (List.finRange (n + 1)).Perm (b :: (List.finRange n).map b.succAbove) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (List.nodup_finRange _) ?_ ?_
    · refine List.nodup_cons.2 ⟨fun h => ?_, (List.nodup_finRange n).map Fin.succAbove_right_injective⟩
      obtain ⟨a, -, ha⟩ := List.mem_map.1 h
      exact Fin.succAbove_ne b a ha
    · ext j
      simp only [List.mem_toFinset, List.mem_finRange, List.mem_cons, List.mem_map, true_and, true_iff]
      rcases Fin.eq_self_or_eq_succAbove b j with h | ⟨a, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, h.symm⟩
  have q := p.flatMap_right (fun c => ((b.insertNth (α := fun _ => List State) [] M : Moments (n + 1)) c).map
    fun s => (⟨∅, c, s⟩ : Way (n + 1)))
  rw [List.flatMap_cons, List.flatMap_map] at q
  simp only [Fin.insertNth_apply_same, List.map_nil, List.nil_append, Fin.insertNth_apply_succAbove] at q
  refine List.Perm.trans (List.Perm.of_eq ?_) q.symm
  simp only [row, List.map_flatMap, List.map_map]
  rfl

/-- The action of a process on a way. -/
def goes (u : Process n) (w : Way n) : Way n := u.foldl (fun w m => moveWay m w) w

theorem draw_way (u : Process n) : ∀ p : Act n, draw (way p u) = (draw p).map (goes u) := by
  induction u with
  | nil => intro p; exact (List.map_id _).symm
  | cons m u ih =>
    intro p
    have := ih (p.move m)
    rw [draw, List.map_map] at this
    exact this

/-- A run with a single setting at a single strip. -/
def single (c : Fin n) (s : State) : Moments n := fun d => if d = c then [s] else []

theorem single_goes (u : Process n) : ∀ w : Way n,
    u.foldl (fun M m => m.onMoments M) (single w.strip w.set) = single (goes u w).strip (goes u w).set ∧
      (goes u w).yes = w.yes := by
  induction u with
  | nil => exact fun w => ⟨rfl, rfl⟩
  | cons m u ih =>
    intro w
    have e : m.onMoments (single w.strip w.set) = single (moveWay m w).strip (moveWay m w).set ∧
        (moveWay m w).yes = w.yes := by
      cases m with
      | step a =>
        by_cases h : w.strip = a
        · subst h
          refine ⟨funext fun d => ?_, by simp [moveWay]⟩
          by_cases q : d = w.strip
          · subst q; simp [Move.onMoments, single, moveWay]
          · simp [Move.onMoments, single, moveWay, q]
        · refine ⟨funext fun d => ?_, by simp [moveWay, h]⟩
          by_cases q : d = a
          · subst q; simp [Move.onMoments, single, moveWay, h, Ne.symm h]
          · simp [Move.onMoments, single, moveWay, h, q]
      | swap a b =>
        refine ⟨funext fun d => ?_, rfl⟩
        show (if Equiv.swap a b d = w.strip then [w.set] else []) = if d = Equiv.swap a b w.strip then [w.set] else []
        by_cases q : d = Equiv.swap a b w.strip
        · rw [if_pos q, if_pos (by rw [q, Equiv.swap_apply_self])]
        · rw [if_neg q, if_neg fun h => q (by rw [← h, Equiv.swap_apply_self])]
    obtain ⟨a, b⟩ := ih (moveWay m w)
    exact ⟨by rw [List.foldl_cons, e.1]; exact a, b.trans e.2⟩

theorem same_goes {u v : Process n}
    (h : ∀ M : Moments n, u.foldl (fun M s => s.onMoments M) M = v.foldl (fun M s => s.onMoments M) M) :
    goes u = goes v := by
  funext w
  obtain ⟨a, a'⟩ := single_goes u w
  obtain ⟨b, b'⟩ := single_goes v w
  have e : single (goes u w).strip (goes u w).set = single (goes v w).strip (goes v w).set := by rw [← a, ← b, h]
  have k := congrFun e (goes u w).strip
  have hs : (goes u w).strip = (goes v w).strip := by
    by_contra ne
    simp [single, ne] at k
  have ht : (goes u w).set = (goes v w).set := by
    rw [hs] at k; simpa [single] using k
  exact Way.ext (a'.trans b'.symm) hs ht

/-- **Each rule of `OneDrawing.lean` is a calculation on rows.** -/
theorem every_rule_is_calculated {p q : Act n} (h : One p q) : SameDrawing p q := by
  refine ⟨(OneDrawing.one_leaves_the_same h).1, ?_⟩
  induction h with
  | refl p => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | move m _ ih => exact ih.map _ (moveWay_next m)
  | beside _ _ a b => exact .side a b
  | room b _ ih => exact ih.map (roomWay b) fun w => rfl
  | ask i c _ ih => exact ih.map _ (askWay_next i c)
  | begins M m => exact .of_perm (row_move M m)
  | together M M' => exact .of_perm (row_together M M')
  | unvisited M b => exact .of_perm (row_room M b)
  | same_way p u v h => rw [draw_way, draw_way, same_goes h]; exact .refl _
  | crossing M a there =>
    have e : Function.update M a (M a ++ [(true, true), (false, true), (false, false), (true, false)])
        = fun c => M c ++ (if c = a then [(true, true), (false, true), (false, false), (true, false)] else []) := by
      funext c; by_cases h : c = a
      · subst h; simp
      · simp [h]
    show Calc (row _) (row M)
    rw [e]
    refine (Calc.of_perm (row_together M _).symm).trans ?_
    rw [row_one]
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ there
    have hm : (⟨∅, a, s⟩ : Way _) ∈ row M :=
      List.mem_flatMap.2 ⟨a, List.mem_finRange a, List.mem_map.2 ⟨s, hs, rfl⟩⟩
    have p := List.perm_cons_erase hm
    have q : (row M).Perm ((row M).erase ⟨∅, a, s⟩ ++ [⟨∅, a, s⟩]) := p.trans (List.perm_append_singleton _ _).symm
    refine (Calc.side (.of_perm q) (.refl _)).trans ?_
    rw [List.append_assoc]
    exact (Calc.side (.refl _) (whole_round ∅ a s)).trans (.of_perm q.symm)
  | apart p m i c h =>
    refine .of_perm (.of_eq ?_)
    simp only [draw, List.map_map]
    refine List.map_congr_left fun w _ => ?_
    cases m with
    | step a =>
      have ne : a ≠ c := h
      have ne' : ¬ c = a := fun e => ne e.symm
      by_cases x : w.strip = a
      · simp [moveWay, askWay, x, ne]
      · by_cases y : w.strip = c
        · simp [moveWay, askWay, y, ne']
        · simp [moveWay, askWay, x, y]
    | swap a b =>
      simp only [Touches, not_or] at h
      have fc : Equiv.swap a b c = c := Equiv.swap_apply_of_ne_of_ne (Ne.symm h.1) (Ne.symm h.2)
      have iff : (Equiv.swap a b w.strip = c) = (w.strip = c) :=
        propext ⟨fun e => (Equiv.swap a b).injective (e.trans fc.symm), fun e => e ▸ fc⟩
      by_cases y : w.strip = c
      · simp [moveWay, askWay, y, fc]
      · simp [moveWay, askWay, y, iff]
  | own_step p i c =>
    refine .of_perm (.of_eq ?_)
    simp only [draw, List.map_map]
    refine List.map_congr_left fun w _ => ?_
    by_cases y : w.strip = c <;> simp [moveWay, askWay, y]
  | to_each p q i c => simp only [draw, List.map_append]; exact .refl _
  | order_room p b i c =>
    refine .of_perm (.of_eq ?_)
    simp only [draw, List.map_map]
    refine List.map_congr_left fun w _ => ?_
    by_cases y : w.strip = c
    · simp [roomWay, askWay, y]
    · simp [roomWay, askWay, y]
  | order_ask p i j c d ij cd =>
    refine .of_perm (.of_eq ?_)
    simp only [draw, List.map_map]
    refine List.map_congr_left fun w _ => ?_
    by_cases x : w.strip = c
    · simp [askWay, x, cd]
    · by_cases y : w.strip = d
      · simp [askWay, y, Ne.symm cd]
      · simp [askWay, x, y]

end Paper50.InMarks
end

section
open Matrix Complex Filter Topology

namespace Paper50.InMarks

open Paper50.OneDrawing (Act way several One ids asks asks_perm question_and_several several_run ids_several
  step_apply swap_apply' scales rest_is_new)
open Paper50.InOrder (z_next)

variable {n : ℕ}

/-! ## The amplitude that remains in a row -/

/-- The amplitude that remains at the strip `c` with the page `Y`: the sum of the amplitudes of the ways at `c` on
which exactly the questions in `Y` are answered yes. -/
noncomputable def tally (r : Row n) (Y : Finset ℕ) (c : Fin n) : ℂ :=
  (r.map fun w => if w.yes = Y ∧ w.strip = c then z w.set else 0).sum

theorem tally_append (a b : Row n) (Y : Finset ℕ) (c : Fin n) : tally (a ++ b) Y c = tally a Y c + tally b Y c := by
  simp [tally]

theorem tally_cons (w : Way n) (r : Row n) (Y : Finset ℕ) (c : Fin n) :
    tally (w :: r) Y c = (if w.yes = Y ∧ w.strip = c then z w.set else 0) + tally r Y c := by simp [tally]

theorem tally_calc {a b : Row n} (h : Calc a b) (Y : Finset ℕ) (c : Fin n) : tally a Y c = tally b Y c := by
  induction h with
  | refl a => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | side _ _ a b => rw [tally_append, tally_append, a, b]
  | order a b => rw [tally_append, tally_append, add_comm]
  | crossing w =>
    simp only [tally_cons]
    by_cases q : w.yes = Y ∧ w.strip = c
    · have e : I * (I * z w.set) = -z w.set := by rw [← mul_assoc, I_mul_I]; ring
      simp only [Way.next, q, and_self, if_true, z_next, e]; ring
    · simp [Way.next, q]

theorem tally_counts (r : Row n) (Y : Finset ℕ) (c : Fin n) : tally r Y c =
    (((r.count ⟨Y, c, (true, true)⟩ : ℤ) - r.count ⟨Y, c, (false, false)⟩ : ℤ) : ℂ) * (1 + I) +
    (((r.count ⟨Y, c, (false, true)⟩ : ℤ) - r.count ⟨Y, c, (true, false)⟩ : ℤ) : ℂ) * (-1 + I) := by
  induction r with
  | nil => simp [tally]
  | cons w r ih =>
    rw [tally_cons, ih]
    obtain ⟨Z, d, p, q⟩ := w
    by_cases h : Z = Y ∧ d = c
    · obtain ⟨rfl, rfl⟩ := h
      cases p <;> cases q <;> simp [z] <;> ring
    · have k : ∀ s, ((⟨Z, d, (p, q)⟩ : Way n) == ⟨Y, c, s⟩) = false := fun s => by
        rw [beq_eq_false_iff_ne]; intro e; exact h ⟨congrArg Way.yes e, congrArg Way.strip e⟩
      simp [List.count_cons, k, h]

/-! ## The amplitude after each operation -/

theorem tally_row (M : Moments n) (Y : Finset ℕ) (c : Fin n) :
    tally (row M) Y c = if Y = ∅ then M.amplitude c else 0 := by
  have inner : ∀ d : Fin n, (((M d).map fun s => (⟨∅, d, s⟩ : Way n)).map
      fun w => if w.yes = Y ∧ w.strip = c then z w.set else 0).sum = if d = c then (if Y = ∅ then M.amplitude c else 0) else 0 := by
    intro d
    rw [List.map_map]
    show ((M d).map fun s => if (∅ : Finset ℕ) = Y ∧ d = c then z s else 0).sum = _
    by_cases h : d = c
    · subst h
      by_cases y : Y = ∅
      · subst y; simp [Moments.amplitude]
      · simp [y, Ne.symm y]
    · simp [h]
  rw [tally, row, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  have : (List.sum ∘ fun d => ((M d).map fun s => (⟨∅, d, s⟩ : Way n)).map
      fun w => if w.yes = Y ∧ w.strip = c then z w.set else 0) = fun d => if d = c then (if Y = ∅ then M.amplitude c else 0) else 0 :=
    funext inner
  rw [this, ← Fin.sum_univ_def]
  simp

theorem tally_move (m : Move n) (r : Row n) (Y : Finset ℕ) : tally (r.map (moveWay m)) Y = m.matrix *ᵥ tally r Y := by
  funext c
  cases m with
  | step a =>
    rw [step_apply]
    induction r with
    | nil => simp [tally]
    | cons w r ih =>
      rw [List.map_cons, tally_cons, tally_cons, ih, mul_add]
      congr 1
      by_cases x : w.strip = a
      · by_cases y : a = c
        · subst y; simp [moveWay, x, InOrder.z_next]
        · simp [moveWay, x, y]
      · by_cases y : w.strip = c
        · have : ¬ c = a := fun e => x (y.trans e)
          simp [moveWay, y, this]
        · simp [moveWay, x, y]
  | swap a b =>
    rw [swap_apply']
    induction r with
    | nil => simp [tally]
    | cons w r ih =>
      rw [List.map_cons, tally_cons, tally_cons, ih]
      congr 1
      have : (Equiv.swap a b w.strip = c) ↔ (w.strip = Equiv.swap a b c) :=
        ⟨fun h => by rw [← h, Equiv.swap_apply_self], fun h => by rw [h, Equiv.swap_apply_self]⟩
      simp only [moveWay, this]

theorem tally_way (u : Process n) : ∀ (p : Act n) (Y : Finset ℕ), tally (draw (way p u)) Y = matrix u *ᵥ tally (draw p) Y := by
  induction u with
  | nil => intro p Y; simp [way, Paper50.matrix]
  | cons m u ih =>
    intro p Y
    have : matrix (m :: u) = matrix u * m.matrix := by simp [Paper50.matrix]
    rw [this, ← Matrix.mulVec_mulVec, ← tally_move]
    exact ih (p.move m) Y

theorem tally_several (S : CoherentSum n) (ne : S ≠ []) (p : Act n) (Y : Finset ℕ) :
    tally (draw (several p S)) Y = S.matrix *ᵥ tally (draw p) Y := by
  induction S with
  | nil => exact absurd rfl ne
  | cons u S ih =>
    cases S with
    | nil => rw [several, tally_way]; simp [CoherentSum.matrix]
    | cons v S =>
      have m : CoherentSum.matrix (u :: v :: S) = matrix u + CoherentSum.matrix (v :: S) := by simp [CoherentSum.matrix]
      rw [m, Matrix.add_mulVec, ← ih (List.cons_ne_nil _ _), ← tally_way]
      funext c; exact tally_append _ _ _ _

theorem tally_room (r : Row n) (b : Fin (n + 1)) (Y : Finset ℕ) :
    tally (r.map (roomWay b)) Y b = 0 ∧ ∀ c, tally (r.map (roomWay b)) Y (b.succAbove c) = tally r Y c := by
  induction r with
  | nil => simp [tally]
  | cons w r ih =>
    refine ⟨?_, fun c => ?_⟩
    · rw [List.map_cons, tally_cons, ih.1, add_zero]; simp [roomWay, Fin.succAbove_ne]
    · rw [List.map_cons, tally_cons, tally_cons, ih.2 c]; simp [roomWay]

/-- Only questions that have been put are answered. -/
theorem yes_in (p : Act n) : ∀ w ∈ draw p, w.yes ⊆ ids p := by
  induction p with
  | run M =>
    intro w hw
    obtain ⟨c, -, h⟩ := List.mem_flatMap.1 hw
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 h
    exact Finset.empty_subset _
  | move p m ih =>
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    have : (moveWay m v).yes = v.yes := by cases m with
      | step a => simp only [moveWay]; split_ifs <;> rfl
      | swap a b => rfl
    rw [this]; exact ih v hv
  | beside p q a b =>
    intro w hw
    rcases List.mem_append.1 hw with h | h
    · exact (a w h).trans Finset.subset_union_left
    · exact (b w h).trans Finset.subset_union_right
  | room p b ih =>
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact ih v hv
  | ask p i c ih =>
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    simp only [askWay, ids]
    split_ifs
    · exact Finset.insert_subset_insert _ (ih v hv)
    · exact (ih v hv).trans (Finset.subset_insert _ _)

theorem tally_ask (k : ℕ) (c : Fin n) (r : Row n) (fresh : ∀ w ∈ r, k ∉ w.yes) {Y : Finset ℕ} (hY : k ∉ Y) (d : Fin n) :
    tally (r.map (askWay k c)) (insert k Y) d = (if d = c then tally r Y c else 0) ∧
    tally (r.map (askWay k c)) Y d = if d = c then 0 else tally r Y d := by
  induction r with
  | nil => simp [tally]
  | cons w r ih =>
    obtain ⟨a, b⟩ := ih fun v hv => fresh v (List.mem_cons_of_mem _ hv)
    have fw := fresh w List.mem_cons_self
    have e : (insert k w.yes = insert k Y) = (w.yes = Y) := propext
      ⟨fun h => by rw [← Finset.erase_insert fw, h, Finset.erase_insert hY], fun h => by rw [h]⟩
    have e' : ¬ insert k w.yes = Y := fun h => hY (h ▸ Finset.mem_insert_self _ _)
    have e'' : ¬ w.yes = insert k Y := fun h => fw (h ▸ Finset.mem_insert_self _ _)
    simp only [List.map_cons, tally_cons, a, b]
    by_cases x : w.strip = c
    · by_cases y : d = c
      · subst y; simp [askWay, x, e, e']
      · have : ¬ c = d := Ne.symm y
        simp [askWay, x, y, this, e']
    · by_cases y : d = c
      · subst y; simp [askWay, x, e'']
      · simp [askWay, x, y, e'']

/-! ## Amounts -/

/-- The sum of the squared moduli of the amplitudes that remain with the page `Y`. -/
noncomputable def amount (r : Row n) (Y : Finset ℕ) : ℝ := ∑ c, ‖tally r Y c‖ ^ 2

/-- The sum of the amounts of all pages. -/
noncomputable def total (p : Act n) : ℝ := ∑ Y ∈ (ids p).powerset, amount (draw p) Y

theorem amount_nonneg (r : Row n) (Y : Finset ℕ) : 0 ≤ amount r Y := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem amount_calc {a b : Row n} (h : Calc a b) (Y : Finset ℕ) : amount a Y = amount b Y := by
  simp only [amount, tally_calc h]

theorem amount_nat (r : Row n) (Y : Finset ℕ) : ∃ m : ℕ, amount r Y = m := by
  have one : ∀ c, ∃ m : ℕ, ‖tally r Y c‖ ^ 2 = m := fun c => by
    rw [tally_counts]
    generalize ((r.count ⟨Y, c, (true, true)⟩ : ℤ) - r.count ⟨Y, c, (false, false)⟩) = a
    generalize ((r.count ⟨Y, c, (false, true)⟩ : ℤ) - r.count ⟨Y, c, (true, false)⟩) = b
    refine ⟨((a - b) ^ 2 + (a + b) ^ 2).toNat, ?_⟩
    have pos : 0 ≤ (a - b) ^ 2 + (a + b) ^ 2 := by positivity
    have : (((((a - b) ^ 2 + (a + b) ^ 2).toNat : ℕ) : ℤ) : ℝ) = (((a - b) ^ 2 + (a + b) ^ 2 : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg pos]
    rw [Complex.sq_norm, Complex.normSq_apply]
    have c := this
    push_cast at c ⊢
    rw [c]; simp; ring
  choose m hm using one
  exact ⟨∑ c, m c, by simp [amount, hm]⟩

theorem amount_several {S : CoherentSum n} (ne : S ≠ []) (free : S.NoLoss) :
    ∃ N : ℕ, 0 < N ∧ ∀ (p : Act n) Y, amount (draw (several p S)) Y = N * amount (draw p) Y := by
  obtain ⟨N, pos, h⟩ := scales free
  exact ⟨N, pos, fun p Y => by simp only [amount]; rw [tally_several S ne]; exact h _⟩

theorem amount_room (p : Act n) (b : Fin (n + 1)) (Y : Finset ℕ) : amount (draw (p.room b)) Y = amount (draw p) Y := by
  obtain ⟨a, c⟩ := tally_room (draw p) b Y
  simp only [amount, draw, Fin.sum_univ_succAbove _ b, a, c]
  simp

theorem amount_ask (p : Act n) {k : ℕ} (c : Fin n) (hk : k ∉ ids p) {Y : Finset ℕ} (hY : k ∉ Y) :
    amount (draw (p.ask k c)) (insert k Y) = ‖tally (draw p) Y c‖ ^ 2 ∧
    amount (draw (p.ask k c)) Y + amount (draw (p.ask k c)) (insert k Y) = amount (draw p) Y := by
  have t := tally_ask k c (draw p) (fun w hw h => hk (yes_in p w hw h)) hY
  have one : amount (draw (p.ask k c)) (insert k Y) = ‖tally (draw p) Y c‖ ^ 2 := by
    simp only [amount, draw, (t _).1]
    rw [Finset.sum_eq_single c] <;> simp +contextual
  refine ⟨one, ?_⟩
  simp only [amount, draw, (t _).1, (t _).2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases h : d = c
  · subst h; simp
  · simp [h]

theorem total_run (M : Moments n) : total (Act.run M) = ∑ c, ‖M.amplitude c‖ ^ 2 := by
  simp [total, ids, amount, draw, tally_row]

theorem total_several {S : CoherentSum n} (ne : S ≠ []) (free : S.NoLoss) (p : Act n) :
    ∃ N : ℕ, 0 < N ∧ total (several p S) = N * total p := by
  obtain ⟨N, pos, h⟩ := amount_several ne free
  exact ⟨N, pos, by simp only [total, ids_several S ne, h, Finset.mul_sum]⟩

theorem total_room (p : Act n) (b : Fin (n + 1)) : total (p.room b) = total p := by
  simp only [total, ids, amount_room]

theorem no_mem {p : Act n} {k : ℕ} (hk : k ∉ ids p) {Y : Finset ℕ} (h : Y ∈ (ids p).powerset) : k ∉ Y :=
  fun x => hk (Finset.mem_powerset.1 h x)

theorem total_ask (p : Act n) {k : ℕ} (c : Fin n) (hk : k ∉ ids p) : total (p.ask k c) = total p := by
  simp only [total, ids]
  rw [Finset.sum_powerset_insert hk, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Y hY => (amount_ask p c hk (no_mem hk hY)).2

/-! ## Courses with a nonzero total -/

/-- The total of the course is not zero: not all ways have cancelled. -/
def Left (p : Course n) : Prop := total (act p) ≠ 0

/-! ## Operations, further strips and questions preserve this property -/

theorem ids_ways (p : Course n) {S : CoherentSum n} (ne : S ≠ []) : ids (act (p.ways S)) = ids (act p) := ids_several S ne _

theorem left_ways {p : Course n} {S : CoherentSum n} (hp : Proper (p.ways S)) : Left (p.ways S) ↔ Left p := by
  obtain ⟨N, pos, e⟩ := total_several hp.2.1 hp.2.2 (act p)
  have N0 : (N : ℝ) ≠ 0 := by exact_mod_cast pos.ne'
  show total (several (act p) S) ≠ 0 ↔ total (act p) ≠ 0
  rw [e]; simp [N0]

theorem left_room {p : Course n} {b : Fin (n + 1)} : Left (p.room b) ↔ Left p := by
  show total ((act p).room b) ≠ 0 ↔ _; rw [total_room]; rfl

theorem left_ask {p : Course n} {k : ℕ} {c : Fin n} (hp : Proper (p.ask k c)) : Left (p.ask k c) ↔ Left p := by
  show total ((act p).ask k c) ≠ 0 ↔ _; rw [total_ask _ _ hp.2]; rfl

/-! ## A question at each strip -/

/-- A question at each strip of a list, each with its own name. -/
def askEach (ν : Fin n → ℕ) (p : Course n) (l : List (Fin n)) : Course n := l.foldl (fun p c => p.ask (ν c) c) p

theorem act_each (ν : Fin n → ℕ) (l : List (Fin n)) : ∀ p : Course n, act (askEach ν p l) = asks ν (act p) l := by
  induction l with
  | nil => exact fun p => rfl
  | cons c l ih => exact fun p => ih (p.ask (ν c) c)

theorem new_ones {ν : Fin n → ℕ} (hν : Function.Injective ν) {c : Fin n} {l : List (Fin n)} (hn : (c :: l).Nodup)
    {p : Course n} (fresh : ∀ d ∈ c :: l, ν d ∉ ids (act p)) : ∀ d ∈ l, ν d ∉ ids (act (p.ask (ν c) c)) := fun d hd h => by
  rcases Finset.mem_insert.1 h with h | h
  · exact (List.nodup_cons.1 hn).1 (hν h ▸ hd)
  · exact fresh d (List.mem_cons_of_mem _ hd) h

theorem proper_each {ν : Fin n → ℕ} (hν : Function.Injective ν) (l : List (Fin n)) : ∀ p : Course n, l.Nodup →
    (∀ c ∈ l, ν c ∉ ids (act p)) → Proper p → Proper (askEach ν p l) := by
  induction l with
  | nil => exact fun p _ _ h => h
  | cons c l ih =>
    intro p hn fresh h
    exact ih (p.ask (ν c) c) (List.nodup_cons.1 hn).2 (new_ones hν hn fresh) ⟨h, fresh c List.mem_cons_self⟩

theorem live_asks (ν : Fin n → ℕ) (hν : Function.Injective ν) (l : List (Fin n)) :
    ∀ p : Act n, l.Nodup → (∀ c ∈ l, ν c ∉ ids p) → total (asks ν p l) = total p := by
  induction l with
  | nil => exact fun p _ _ => rfl
  | cons c l ih =>
    intro p hn fresh
    have nc := List.nodup_cons.1 hn
    exact (ih (p.ask (ν c) c) nc.2 fun d hd h => by
      rcases Finset.mem_insert.1 h with h | h
      · exact nc.1 (hν h ▸ hd)
      · exact fresh d (List.mem_cons_of_mem _ hd) h).trans (total_ask p c (fresh c List.mem_cons_self))

end Paper50.InMarks
end

open Paper50.InMarks in
#print axioms every_rule_is_calculated
