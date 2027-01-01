/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
Foundation inputs: revision 2026-12-31.1. This file makes no further assumption about the world.
-/
import WhatIsLeftTells

/-!
# The relative frequency of one further answer

Let `X` be a course and `Y` one of its pages. `hit O X k c Y` is the relative frequency with which the page is `Y` and a
further question, put at the strip `c`, is answered yes.

* `hit_move`: an operation among the other strips does not change it.
* `hit_same`: it is equal for two courses with the same questions, with equal amplitudes, and with ways at the same strips
  for the same pages.
* `hit_zero`: it is zero at a strip where no page has an amplitude. This is not immediate, because ways may be present
  there and cancel.
* `hit_left`: among courses with the same questions, in which the same pages occur, it depends on the amplitudes only. It
  does not matter at which strips there are ways that cancel.
-/

set_option autoImplicit false

open Matrix Complex

namespace Paper50.InMarks
open Paper50.OneDrawing (Act way several ids asks)
open Minimal.Stages.Own (Doing sums num G)
open Classical

variable {n m : ℕ}

noncomputable def hit (O : Occupant) (X : Course n) (k : ℕ) (c : Fin n) (Y : Finset ℕ) : ℝ := pageShare O (X.ask k c) fun Z => Z = insert k Y

/-- A proper course with a nonzero total, one of its pages, and a new name for a further question. -/
structure Ok (X : Course n) (k : ℕ) (Y : Finset ℕ) : Prop where
  proper : Proper X
  left : Left X
  new : k ∉ ids (act X)
  page : Y ⊆ ids (act X)

theorem Ok.fresh {X : Course n} {k : ℕ} {Y : Finset ℕ} (h : Ok X k Y) : k ∉ Y := fun x => h.new (h.page x)
theorem Ok.asked {X : Course n} {k : ℕ} {Y : Finset ℕ} (h : Ok X k Y) (c : Fin n) : Proper (X.ask k c) ∧ Left (X.ask k c) :=
  have p : Proper (X.ask k c) := ⟨h.proper, h.new⟩
  ⟨p, (left_ask p).2 h.left⟩
theorem Ok.ways {X : Course n} {k : ℕ} {Y : Finset ℕ} (h : Ok X k Y) {F : List (Doing n)} (ne : F ≠ []) (free : (ops F).NoLoss) : Ok (X.ways (ops F)) k Y := by
  have p : Proper (X.ways (ops F)) := ⟨h.proper, ops_ne ne, free⟩
  have i := ids_ways X (ops_ne ne)
  exact ⟨p, (left_ways p).2 h.left, by rw [i]; exact h.new, by rw [i]; exact h.page⟩
theorem Ok.room {X : Course n} {k : ℕ} {Y : Finset ℕ} (h : Ok X k Y) (r : Fin (n + 1)) : Ok (X.room r) k Y :=
  ⟨h.proper, left_room.2 h.left, h.new, h.page⟩

theorem hit_nonneg (O : Occupant) (X : Course n) (k : ℕ) (c : Fin n) (Y : Finset ℕ) : 0 ≤ hit O X k c Y := pageShare_nonneg _ _

section
variable {X X' : Course n} {k : ℕ} {Y : Finset ℕ}

theorem draws_same {p q : Act n} (i : ids p = ids q) (h : draw p = draw q) : SameDrawing p q := ⟨i, by rw [h]; exact .refl _⟩

/-- An operation among the other strips does not change the relative frequency. -/
theorem hit_move (h : Ok X k Y) {F : List (Doing n)} (ne : F ≠ []) (free : (ops F).NoLoss) {c d : Fin n} (at_d : ∀ P ∈ F, P.src d = c) :
    Sure fun O => hit O X k c Y = hit O (X.ways (ops F)) k d Y := by
  have i := ids_ways X (ops_ne ne)
  have i' := ids_ways (X.ask k c) (ops_ne ne)
  refine (sure_link (b := X.ask k c) (b' := (X.ways (ops F)).ask k d) (.ways (ops F) .now) .now ⟨(h.asked c).1, ops_ne ne, free⟩
    ((h.ways ne free).asked d).1 ?_ ?_ (h.asked c).2 ((h.ways ne free).asked d).2).mono fun O _ a => a _
  · refine draws_same ?_ (ask_ops ne at_d _ _)
    rw [i']; show insert k _ = insert k _; rw [i]
  · show insert k _ = insert k _; rw [i]

theorem hit_room (h : Ok X k Y) (r : Fin (n + 1)) (c : Fin n) : Sure fun O => hit O X k c Y = hit O (X.room r) k (r.succAbove c) Y := by
  refine (sure_link (b := X.ask k c) (b' := (X.room r).ask k (r.succAbove c)) (.room r .now) .now (h.asked c).1
    ((h.room r).asked _).1 ?_ rfl (h.asked c).2 ((h.room r).asked _).2).mono fun O _ a => a _
  refine draws_same rfl ?_
  simp only [act, draw, List.map_map]
  refine List.map_congr_left fun w _ => ?_
  by_cases q : w.strip = c <;> simp [askWay, roomWay, q]

/-- Two courses with the same questions, with equal amplitudes, and with ways at the same strips for the same pages
have equal relative frequencies. -/
theorem hit_same (h : Ok X k Y) (h' : Ok X' k Y) (i : ids (act X) = ids (act X')) (t : ∀ Z s, tally (draw (act X)) Z s = tally (draw (act X')) Z s)
    (w : ∀ Z s, There (draw (act X)) Z s ↔ There (draw (act X')) Z s) (c : Fin n) : Sure fun O => hit O X k c Y = hit O X' k c Y := by
  have ne : twiceF n ≠ [] := by simp [twiceF]
  have one : ∀ P ∈ twiceF n, P.src c = c := fun P hP => by simp only [twiceF, List.mem_cons, List.not_mem_nil, or_false] at hP; rcases hP with rfl | rfl <;> rfl
  have s : SameDrawing (act ((X.ways (ops (twiceF n))).ask k c)) (act ((X'.ways (ops (twiceF n))).ask k c)) := by
    refine ⟨?_, ?_⟩
    · show insert k _ = insert k _; rw [ids_ways _ (ops_ne ne), ids_ways _ (ops_ne ne), i]
    · show Calc ((draw (several (act X) _)).map _) ((draw (several (act X') _)).map _)
      rw [draw_twice, draw_twice]
      refine (one_when_doubled t w).map _ fun v => ?_
      by_cases q : v.strip = c <;> simp [askWay, Way.next, q]
  refine ((hit_move h ne twiceF_free one).and (hit_move h' ne twiceF_free one)).mono fun O _ a => ?_
  rw [a.1, a.2]; exact pageShare_same s _

theorem swap_free (c d : Fin n) : (ops [(⟨Equiv.swap c d, fun _ => 0⟩ : Doing n)]).NoLoss :=
  free_of_same one_pos fun z => by funext s; simp [sums, Doing.back]

/-- Two strips with equal amplitudes, and with ways for the same pages, have equal relative frequencies. -/
theorem hit_alike (h : Ok X k Y) {c d : Fin n} (t : ∀ Z, tally (draw (act X)) Z c = tally (draw (act X)) Z d)
    (w : ∀ Z, There (draw (act X)) Z c ↔ There (draw (act X)) Z d) : Sure fun O => hit O X k c Y = hit O X k d Y := by
  have ne : [(⟨Equiv.swap c d, fun _ => 0⟩ : Doing n)] ≠ [] := by simp
  have free := swap_free c d
  refine ((hit_move h ne free (c := c) (d := d) fun P hP => by rw [List.mem_singleton.1 hP]; simp).and
    (hit_same (h.ways ne free) h (ids_ways _ (ops_ne ne)) (fun Z s => ?_) (fun Z s => ?_) d)).mono fun O _ a => a.1.trans a.2
  · show tally (draw (several _ _)) Z s = _
    rw [tally_ops ne]
    simp only [sums, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero, one_mul, add_zero]
    by_cases q : s = c
    · subst q; simp [t]
    · by_cases q' : s = d
      · subst q'; simp [t]
      · rw [Equiv.swap_apply_of_ne_of_ne q q']
  · show There (draw (several _ _)) Z s ↔ _
    rw [there_ops ne]
    simp only [List.mem_singleton, exists_eq_left]
    by_cases q : s = c
    · subst q; simp [w]
    · by_cases q' : s = d
      · subst q'; simp [w]
      · rw [Equiv.swap_apply_of_ne_of_ne q q']

theorem hit_absent {O : Occupant} (W : AsWritten O) (h : Ok X k Y) {c : Fin n} (no : ¬ There (draw (act X)) Y c) : hit O X k c Y = 0 := by
  refine pageShare_none fun x d e => no ?_
  obtain ⟨w, hw, ew⟩ := W.question _ x (h.asked c).1 d
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (show w ∈ (draw (act X)).map (askWay k c) from hw)
  have nv : k ∉ v.yes := fun q => h.new (yes_in _ v hv q)
  rw [← ew] at e
  by_cases q : v.strip = c
  · refine ⟨v, hv, ?_, q⟩
    rw [askWay, if_pos q] at e
    rw [← Finset.erase_insert nv, show insert k v.yes = insert k Y from e, Finset.erase_insert h.fresh]
  · rw [askWay, if_neg q] at e
    exact absurd (e ▸ Finset.mem_insert_self k Y) nv

theorem hit_add (h : Ok X k Y) : Sure fun O => ∑ c, hit O X k c Y = pageShare O X fun Z => Z = Y := sure_add h.proper h.left h.new h.page

/-- The relative frequency of a page is unchanged by a later operation. -/
theorem page_ways (h : Ok X k Y) {F : List (Doing n)} (ne : F ≠ []) (free : (ops F).NoLoss) :
    Sure fun O => (pageShare O (X.ways (ops F)) fun Z => Z = Y) = pageShare O X fun Z => Z = Y := by
  have h' := h.ways ne free
  refine (sure_before (.ways (ops F) .now) h'.proper h.left).mono fun O W a => ?_
  rw [← a fun Z => Z = Y]
  exact pageShare_congr fun x d => by
    have := page_in W h'.proper d
    rw [ids_ways _ (ops_ne ne)] at this
    rw [Finset.inter_eq_left.2 this]
theorem page_room (h : Ok X k Y) (r : Fin (n + 1)) : Sure fun O => (pageShare O (X.room r) fun Z => Z = Y) = pageShare O X fun Z => Z = Y := by
  have h' := h.room r
  refine (sure_before (.room r .now) h'.proper h.left).mono fun O W a => ?_
  rw [← a fun Z => Z = Y]
  exact pageShare_congr fun x d => by rw [Finset.inter_eq_left.2 (show O.page x ⊆ ids (act X) from page_in W h'.proper d)]

theorem tally_mix (U : Finset (Fin n)) (Z : Finset ℕ) (s : Fin n) : tally (draw (act (X.ways (ops (mixF U))))) Z s = tally (draw (act X)) Z s := by
  show tally (draw (several _ _)) Z s = _
  rw [tally_ops (mixF_ne U), mixF_sums]
theorem there_mix (U : Finset (Fin n)) (Z : Finset ℕ) (s : Fin n) : There (draw (act (X.ways (ops (mixF U))))) Z s ↔
    There (draw (act X)) Z s ∨ (s ∈ U ∧ ∃ t ∈ U, There (draw (act X)) Z t) := by
  show There (draw (several _ _)) Z s ↔ _
  rw [there_ops (mixF_ne U)]
  constructor
  · rintro ⟨P, hP, h⟩
    rcases mixF_mem hP with e | ⟨i, hi, j, hj, e⟩
    · rw [e] at h; exact .inl h
    · rw [e] at h
      by_cases q : s = i
      · subst q; rw [Equiv.swap_apply_left] at h; exact .inr ⟨hi, j, hj, h⟩
      · by_cases q' : s = j
        · subst q'; rw [Equiv.swap_apply_right] at h; exact .inr ⟨hj, i, hi, h⟩
        · rw [Equiv.swap_apply_of_ne_of_ne q q'] at h; exact .inl h
  · rintro (h | ⟨hs, t, ht, h⟩)
    · exact ⟨⟨1, fun _ => 0⟩, List.mem_cons_self, h⟩
    · exact ⟨_, mixF_swap hs ht, by rw [Equiv.swap_apply_left]; exact h⟩
theorem mix_leaves {U : Finset (Fin n)} {c : Fin n} (h : c ∉ U) : ∀ P ∈ mixF U, P.src c = c := fun P hP => by
  rcases mixF_mem hP with e | ⟨i, hi, j, hj, e⟩
  · rw [e]; rfl
  · rw [e]; exact Equiv.swap_apply_of_ne_of_ne (fun q => h (q ▸ hi)) (fun q => h (q ▸ hj))

/-- The relative frequencies of the strips of `U`, added, are unchanged when these strips are mixed. -/
theorem hit_mix (h : Ok X k Y) (U : Finset (Fin n)) : Sure fun O => ∑ c ∈ U, hit O (X.ways (ops (mixF U))) k c Y = ∑ c ∈ U, hit O X k c Y := by
  have h' := h.ways (mixF_ne U) (mixF_free U)
  refine (((hit_add h).and (hit_add h')).and ((page_ways h (mixF_ne U) (mixF_free U)).and
    (Sure.all fun c : {c // c ∉ U} => hit_move h (mixF_ne U) (mixF_free U) (mix_leaves c.2)))).mono fun O _ a => ?_
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := a
  have s1 := Finset.sum_add_sum_compl U fun c => hit O X k c Y
  have s2 := Finset.sum_add_sum_compl U fun c => hit O (X.ways (ops (mixF U))) k c Y
  have e : ∑ c ∈ Uᶜ, hit O X k c Y = ∑ c ∈ Uᶜ, hit O (X.ways (ops (mixF U))) k c Y := Finset.sum_congr rfl fun c hc => a4 ⟨c, Finset.mem_compl.1 hc⟩
  linarith

/-- A first case of `hit_zero`: there are two such strips, with ways for the same pages. -/
theorem hit_zero_two (h : Ok X k Y) {g g' : Fin n} (ne : g ≠ g') (z : ∀ Z, tally (draw (act X)) Z g = 0) (z' : ∀ Z, tally (draw (act X)) Z g' = 0)
    (w : ∀ Z, There (draw (act X)) Z g ↔ There (draw (act X)) Z g') : Sure fun O => hit O X k g Y = 0 := by
  let r : Fin (n + 1) := Fin.last n
  let U : Finset (Fin (n + 1)) := {r.succAbove g, r}
  have hr := h.room r
  have hm := hr.ways (mixF_ne U) (mixF_free U)
  have gr : r.succAbove g ≠ r := Fin.succAbove_ne _ _
  have g'U : r.succAbove g' ∉ U := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e => ne (Fin.succAbove_right_injective e).symm, Fin.succAbove_ne _ _⟩
  have tr : ∀ Z, tally (draw (act (X.room r))) Z r = 0 := fun Z => (tally_room (draw (act X)) r Z).1
  have ts : ∀ Z c, tally (draw (act (X.room r))) Z (r.succAbove c) = tally (draw (act X)) Z c := fun Z c => (tally_room (draw (act X)) r Z).2 c
  have wr : ∀ Z, ¬ There (draw (act (X.room r))) Z r := by
    rintro Z ⟨v, hv, -, e⟩
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 (show v ∈ (draw (act X)).map (roomWay r) from hv)
    exact Fin.succAbove_ne _ _ e
  have ws : ∀ Z c, There (draw (act (X.room r))) Z (r.succAbove c) ↔ There (draw (act X)) Z c := fun Z c => by
    constructor
    · rintro ⟨v, hv, e, e'⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (show v ∈ (draw (act X)).map (roomWay r) from hv)
      exact ⟨u, hu, e, Fin.succAbove_right_injective e'⟩
    · rintro ⟨u, hu, e, e'⟩
      exact ⟨roomWay r u, List.mem_map_of_mem hu, e, by rw [← e']; rfl⟩
  have tm := fun Z s => tally_mix (X := X.room r) U Z s
  have wm : ∀ Z, (There (draw (act ((X.room r).ways (ops (mixF U))))) Z (r.succAbove g) ↔ There (draw (act X)) Z g) ∧
      (There (draw (act ((X.room r).ways (ops (mixF U))))) Z r ↔ There (draw (act X)) Z g) ∧
      (There (draw (act ((X.room r).ways (ops (mixF U))))) Z (r.succAbove g') ↔ There (draw (act X)) Z g) := fun Z => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [there_mix] <;> simp only [U, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, ws, wr, gr, or_true, or_false, false_or, true_and, or_self]
    rw [← w]; simp
  refine ((((hit_room h r g).and (hit_room h r g')).and ((hit_alike h (fun Z => (z Z).trans (z' Z).symm) w).and (hit_mix hr U))).and
    (((hit_alike hm (c := r.succAbove g) (d := r) (fun Z => by rw [tm, tm, ts, tr, z]) fun Z => (wm Z).1.trans (wm Z).2.1.symm).and
      (hit_alike hm (c := r.succAbove g) (d := r.succAbove g') (fun Z => by rw [tm, tm, ts, ts, z, z']) fun Z => (wm Z).1.trans (wm Z).2.2.symm)).and
      (hit_move hr (mixF_ne U) (mixF_free U) (mix_leaves g'U)))).mono fun O W a => ?_
  obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨a5, a6⟩, a7⟩ := a
  have a8 := hit_absent W hr (wr Y)
  rw [Finset.sum_pair gr, Finset.sum_pair gr, a8] at a4
  linarith

/-- **At a strip where no page has an amplitude the system is never found.** -/
theorem hit_zero (h : Ok X k Y) {g : Fin n} (z : ∀ Z, tally (draw (act X)) Z g = 0) : Sure fun O => hit O X k g Y = 0 := by
  let r : Fin (n + 1) := Fin.last n
  let U : Finset (Fin (n + 1)) := {r.succAbove g, r}
  have hr := h.room r
  have hm := hr.ways (mixF_ne U) (mixF_free U)
  have gr : r.succAbove g ≠ r := Fin.succAbove_ne _ _
  have tz : ∀ Z, tally (draw (act ((X.room r).ways (ops (mixF U))))) Z (r.succAbove g) = 0 ∧ tally (draw (act ((X.room r).ways (ops (mixF U))))) Z r = 0 := fun Z => by
    rw [tally_mix, tally_mix]; exact ⟨((tally_room (draw (act X)) r Z).2 g).trans (z Z), (tally_room (draw (act X)) r Z).1⟩
  have w : ∀ Z, There (draw (act ((X.room r).ways (ops (mixF U))))) Z (r.succAbove g) ↔ There (draw (act ((X.room r).ways (ops (mixF U))))) Z r := fun Z => by
    rw [there_mix, there_mix]
    simp only [U, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, true_or, or_true, true_and]
    tauto
  refine ((hit_room h r g).and ((hit_mix hr U).and ((hit_zero_two hm gr (fun Z => (tz Z).1) (fun Z => (tz Z).2) w).and
    (hit_zero_two hm gr.symm (fun Z => (tz Z).2) (fun Z => (tz Z).1) fun Z => (w Z).symm)))).mono fun O _ a => ?_
  obtain ⟨a1, a2, a3, a4⟩ := a
  rw [Finset.sum_pair gr, Finset.sum_pair gr, a3, a4] at a2
  have := hit_nonneg O (X.room r) k r Y
  have := hit_nonneg O (X.room r) k (r.succAbove g) Y
  rw [a1]; linarith

/-- If there are two further strips without amplitudes, ways for all pages can be produced at every strip without
changing the relative frequencies. -/
theorem hit_filled (h : Ok X k Y) {s g g' : Fin n} (sg : s ≠ g) (sg' : s ≠ g') (gg : g ≠ g') (z : ∀ Z, tally (draw (act X)) Z g = 0) (z' : ∀ Z, tally (draw (act X)) Z g' = 0) :
    ∃ V : Course n, Ok V k Y ∧ ids (act V) = ids (act X) ∧ (∀ Z c, tally (draw (act V)) Z c = tally (draw (act X)) Z c) ∧
      (∀ Z c, There (draw (act V)) Z c ↔ ∃ d, There (draw (act X)) Z d) ∧ Sure fun O => hit O X k s Y = hit O V k s Y := by
  let E : Finset (Fin n) := Finset.univ.erase s
  let U : Finset (Fin n) := {s, g, g'}
  let X1 := X.ways (ops (mixF E))
  let X2 := X1.ways (ops (mixF U))
  let X3 := X2.ways (ops (mixF E))
  have h1 : Ok X1 k Y := h.ways (mixF_ne E) (mixF_free E)
  have h2 : Ok X2 k Y := h1.ways (mixF_ne U) (mixF_free U)
  have h3 : Ok X3 k Y := h2.ways (mixF_ne E) (mixF_free E)
  have sE : s ∉ E := by simp [E]
  have inE : ∀ {c}, c ≠ s → c ∈ E := fun {c} q => by simp [E, q]
  have t1 : ∀ Z c, tally (draw (act X1)) Z c = tally (draw (act X)) Z c := tally_mix E
  have t2 : ∀ Z c, tally (draw (act X2)) Z c = tally (draw (act X)) Z c := fun Z c => (tally_mix U Z c).trans (t1 Z c)
  refine ⟨X3, h3, (ids_ways _ (ops_ne (mixF_ne E))).trans ((ids_ways _ (ops_ne (mixF_ne U))).trans (ids_ways _ (ops_ne (mixF_ne E)))),
    fun Z c => (tally_mix E Z c).trans (t2 Z c), fun Z c => ?_, ?_⟩
  · have w1 := fun c => there_mix (X := X) E Z c
    have w2 := fun c => there_mix (X := X1) U Z c
    have w3 := fun c => there_mix (X := X2) E Z c
    have some1 : ∀ c, There (draw (act X1)) Z c → ∃ d, There (draw (act X)) Z d := fun c x => by
      rcases (w1 c).1 x with x | ⟨-, t, -, x⟩ <;> exact ⟨_, x⟩
    have some2 : ∀ c, There (draw (act X2)) Z c → ∃ d, There (draw (act X)) Z d := fun c x => by
      rcases (w2 c).1 x with x | ⟨-, t, -, x⟩ <;> exact some1 _ x
    constructor
    · intro x; rcases (w3 c).1 x with x | ⟨-, t, -, x⟩ <;> exact some2 _ x
    · rintro ⟨d, x⟩
      have g1 : ∃ t ∈ U, There (draw (act X1)) Z t := by
        by_cases q : d = s
        · subst q; exact ⟨d, by simp [U], (w1 d).2 (.inl x)⟩
        · exact ⟨g, by simp [U], (w1 g).2 (.inr ⟨inE sg.symm, d, inE q, x⟩)⟩
      have s2 : There (draw (act X2)) Z s := (w2 s).2 (.inr ⟨by simp [U], g1⟩)
      have g2 : There (draw (act X2)) Z g := (w2 g).2 (.inr ⟨by simp [U], g1⟩)
      by_cases q : c = s
      · subst q; exact (w3 c).2 (.inl s2)
      · exact (w3 c).2 (.inr ⟨inE q, g, inE sg.symm, g2⟩)
  · refine (((hit_move h (mixF_ne E) (mixF_free E) (mix_leaves sE)).and (hit_move h2 (mixF_ne E) (mixF_free E) (mix_leaves sE))).and
      ((hit_mix h1 U).and (((hit_zero h1 fun Z => (t1 Z g).trans (z Z)).and (hit_zero h1 fun Z => (t1 Z g').trans (z' Z))).and
        ((hit_zero h2 fun Z => (t2 Z g).trans (z Z)).and (hit_zero h2 fun Z => (t2 Z g').trans (z' Z)))))).mono fun O _ a => ?_
    obtain ⟨⟨a1, a2⟩, a3, ⟨a4, a5⟩, a6, a7⟩ := a
    have sum : ∀ f : Fin n → ℝ, ∑ c ∈ U, f c = f s + (f g + f g') := fun f => by
      rw [Finset.sum_insert (by simp [sg, sg']), Finset.sum_pair gg]
    rw [sum, sum, a4, a5] at a3
    change hit O X2 k s Y + (hit O X2 k g Y + hit O X2 k g' Y) = _ at a3
    rw [a6, a7] at a3
    rw [a1, ← a2]; linarith

/-- **The relative frequency depends on the amplitudes only,** for two courses with the same questions in which the
same pages occur. The courses have two further strips without amplitudes, which can always be added. -/
theorem hit_left (h : Ok X k Y) (h' : Ok X' k Y) (i : ids (act X) = ids (act X')) (t : ∀ Z c, tally (draw (act X)) Z c = tally (draw (act X')) Z c)
    (w : ∀ Z, (∃ d, There (draw (act X)) Z d) ↔ ∃ d, There (draw (act X')) Z d) {s g g' : Fin n} (sg : s ≠ g) (sg' : s ≠ g') (gg : g ≠ g')
    (z : ∀ Z, tally (draw (act X)) Z g = 0) (z' : ∀ Z, tally (draw (act X)) Z g' = 0) : Sure fun O => hit O X k s Y = hit O X' k s Y := by
  obtain ⟨V, o, j, u, v, e⟩ := hit_filled h sg sg' gg z z'
  obtain ⟨V', o', j', u', v', e'⟩ := hit_filled h' sg sg' gg (fun Z => (t Z g).symm.trans (z Z)) fun Z => (t Z g').symm.trans (z' Z)
  refine ((e.and e').and (hit_same o o' (j.trans (i.trans j'.symm)) (fun Z c => by rw [u, u', t]) (fun Z c => by rw [v, v', w]) s)).mono fun O _ a => ?_
  rw [a.1.1, a.1.2, a.2]
end

end Paper50.InMarks

open Paper50.InMarks in
#print axioms hit_left
