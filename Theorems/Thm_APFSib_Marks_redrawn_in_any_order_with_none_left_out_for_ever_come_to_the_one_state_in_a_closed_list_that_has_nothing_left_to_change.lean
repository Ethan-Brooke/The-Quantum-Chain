/-
name: APFSib_Marks_redrawn_in_any_order_with_none_left_out_for_ever_come_to_the_one_state_in_a_closed_list_that_has_nothing_left_to_change
title: Marks redrawn in any order with none left out for ever come to the one state in a closed list that has nothing left to change
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 and 25 December 2026, carried on the author's word to the builder (record 290), after the Auditor passed it as a public research companion (350). Placed by the builder with definitions apart from theorems. No landed file is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 At each moment some marks are redrawn and the others are left. If the list of what may come is closed, and each change leaves fewer to come, and one state in it has nothing left to change, the marks come to that state and stay.
 Proved here: Turns.comes, Turns.stays, Turns.part, Turns.still, mem_mix, settles.
note: Sib 706, passed by Auditor 342 and 350. The limits are hers. The page is begun at rest. The list of lines is fixed and in order, and so are the stages and what each is given. In each stage every mark must be offered again after every time, and all the marks redrawn at a moment read the same page. What is not needed is a shared clock inside a stage. A mark that reads late, or another order of stages, is outside this. A research companion under record 196. It stands under no end and changes no count. The twenty results stay with the one drawn example (records 283 and 284), and nothing here is said of the world. Record 193, B06 and call 8 stay charged for the wider claims. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_MarksThatTakeTheirTurnsAndAWayToFollowEveryOrderOut

set_option autoImplicit false

namespace APFSib.AnyOrder

open Filter APFSib.TheMoverDrawn APFBuilder.TheBookDrawn APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach

open APFSib.HeldRingWorld hiding step

section one

variable {α ι : Type} {mk : α → ι → Bool} {c G : ℕ → α}

/-- a mark that would from some moment on be drawn one way comes to stand that way -/
theorem Turns.comes (h : Turns mk c G) (i : ι) (v : Bool) (e : ∀ᶠ t in atTop, mk (G t) i = v) : ∀ᶠ t in atTop, mk (c t) i = v := by
  obtain ⟨u, fair, s⟩ := h
  obtain ⟨T, hT⟩ := eventually_atTop.1 e
  obtain ⟨t₀, h₀, hu⟩ := fair i T
  refine eventually_atTop.2 ⟨t₀ + 1, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rw [s, if_pos hu]; exact hT _ h₀
  | succ t ht ih => rw [s]; split; exacts [hT _ (by omega), ih]

/-- a mark that would be drawn as it stands, as long as it stands so, stands -/
theorem Turns.stays (h : Turns mk c G) (i : ι) (v : Bool) (h0 : mk (c 0) i = v) (k : ∀ t, mk (c t) i = v → mk (G t) i = v) : ∀ t, mk (c t) i = v := by
  obtain ⟨u, -, s⟩ := h
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => rw [s]; split; exacts [k t ih, ih]

/-- some of the marks only -/
theorem Turns.part {β κ : Type} {mk' : β → κ → Bool} {c' G' : ℕ → β} (h : Turns mk c G) (f : κ → ι) (hc : ∀ t k, mk' (c' t) k = mk (c t) (f k)) (hG : ∀ t k, mk' (G' t) k = mk (G t) (f k)) : Turns mk' c' G' := by
  obtain ⟨u, fair, s⟩ := h
  exact ⟨fun k => u (f k), fun k => fair (f k), fun t k => by rw [hc, hc, hG]; exact s t (f k)⟩

/-- if redrawing leaves all as it stands, nothing moves -/
theorem Turns.still (h : Turns mk c G) (told : ∀ x y : α, (∀ i, mk x i = mk y i) → x = y) (x : α) (h0 : c 0 = x) (k : ∀ t, c t = x → G t = x) : ∀ t, c t = x := by
  obtain ⟨u, -, s⟩ := h
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => exact told _ _ fun i => by rw [s, k t ih, ih, ite_self]

end one

theorem mem_mix {ι : Type} (f f' g : ι → Bool) (l : List ι) (h : ∀ i, g i = f i ∨ g i = f' i) : l.map g ∈ mix (l.map f) (l.map f') := by
  induction l with
  | nil => simp [mix]
  | cons i l ih =>
    simp only [List.map_cons, mix, List.mem_flatMap]
    refine ⟨_, ih, ?_⟩
    by_cases e : f i = f' i
    · rw [if_pos e]; rcases h i with a | a <;> simp [a, e]
    · rw [if_neg e]; rcases h i with a | a <;> simp [a]

theorem settles {α ι : Type} {mk : α → ι → Bool} {c G : ℕ → α} (h : Turns mk c G) (l : List ι) (told : ∀ x y : α, (∀ i, mk x i = mk y i) → x = y)
    (F : α → α) (dec : List Bool → α) (hd : ∀ x, dec (l.map (mk x)) = x) (auto : ∀ t, G t = F (c t)) (k : ℕ) (s e : α) (h0 : c 0 = s)
    (ok : Checked (fun x => l.map (mk (F (dec x)))) k (l.map (mk s)) (l.map (mk e)) = true) :
    (∀ t, l.map (mk (c t)) ∈ grow (fun x => l.map (mk (F (dec x)))) k [l.map (mk s)]) ∧ ∀ᶠ t in atTop, c t = e := by
  set F' : List Bool → List Bool := fun x => l.map (mk (F (dec x))) with hF'
  set A := grow F' k [l.map (mk s)] with hA
  simp only [Checked, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨u, fair, step⟩ := h
  have one : ∀ t, l.map (mk (c (t + 1))) ∈ mix (l.map (mk (c t))) (F' (l.map (mk (c t)))) := fun t => by
    rw [hF']; simp only [hd]; rw [← auto t]
    exact mem_mix _ _ _ l fun i => by rw [step]; split; exacts [Or.inr rfl, Or.inl rfl]
  have mem : ∀ t, l.map (mk (c t)) ∈ A := fun t => by
    induction t with
    | zero => rw [h0]; exact ok.1
    | succ t ih => exact ((ok.2 _ ih).1 _ (one t)).1
  refine ⟨mem, ?_⟩
  have inj : ∀ x y : α, l.map (mk x) = l.map (mk y) → x = y := fun x y e => by rw [← hd x, ← hd y, e]
  -- a moment where the fewest changes are still to come
  obtain ⟨t₀, low⟩ : ∃ t₀, ∀ t, height F' k (l.map (mk (c t₀))) ≤ height F' k (l.map (mk (c t))) := by
    have := WellFounded.has_min (measure fun t => height F' k (l.map (mk (c t)))).wf Set.univ ⟨0, trivial⟩
    obtain ⟨t₀, -, h⟩ := this
    exact ⟨t₀, fun t => not_lt.1 (h t trivial)⟩
  have same : ∀ t, t₀ ≤ t → c t = c t₀ := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t ht ih =>
      rcases ((ok.2 _ (mem t)).1 _ (one t)).2 with e | e
      · exact (inj _ _ e).trans ih
      · rw [ih] at e; exact absurd e (not_lt.2 (low _))
  have fix : F (c t₀) = c t₀ := told _ _ fun i => by
    obtain ⟨t, ht, hu⟩ := fair i t₀
    have := step t i
    rw [if_pos hu, auto, same t ht, same (t + 1) (by omega)] at this
    exact this.symm
  have last := (ok.2 _ (mem t₀)).2
  have en : c t₀ = e := by
    rcases last with e' | e'
    · rw [hF'] at e'; simp only [hd, fix, beq_self_eq_true] at e'; exact absurd e' (by simp)
    · exact inj _ _ e'
  exact eventually_atTop.2 ⟨t₀, fun t ht => (same t ht).trans en⟩

end APFSib.AnyOrder
