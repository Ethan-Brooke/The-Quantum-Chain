/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import Asked

/-!
**What the article says of runs whose strips have moments of their own.**
A strip has a moment when an operation moves it, and at no other time. A moment is written as the strip and the place at which it stands then.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.Own
open Simple (turn val Step)
variable [Movers] {n : ℕ}

/-- **the moments of a run,** one operation after another, and for each the strips that it moves -/
def seen : Run n → Reading n → List (Place n)
  | [], _ => []
  | s :: u, x => ((List.finRange n).filter fun a => Met a s).map (fun a => (a, Simple.step (Movers.mv n) s x a)) ++ seen u (Simple.step (Movers.mv n) s x)

omit [Movers] in
theorem comes_map (L : List (Fin n)) (nd : L.Nodup) (y : Reading n) (a : Fin n) : comes (L.map fun a => ((a, y a) : Place n)) a = if a ∈ L then val (y a) else 0 := by
  induction L with
  | nil => simp [comes]
  | cons b L ih =>
    obtain ⟨nb, nd'⟩ := List.nodup_cons.1 nd
    rw [List.map_cons, comes_cons, Pi.add_apply, ih nd', Pi.single_apply]
    by_cases h : a = b
    · subst h; simp [nb]
    · simp [h]

/-- the amplitude is the sum over the moments -/
theorem comes_seen (w : Run n) : ∀ x : Reading n, comes (seen w x) = own w (vec x) := by
  induction w with
  | nil => intro x; rfl
  | cons s u ih =>
    intro x; rw [seen, comes_two, ih, own, act_vec]; congr 1
    funext a; rw [comes_map _ ((List.nodup_finRange n).filter _)]
    simp [vec]

theorem seen_two (u w : Run n) : ∀ x : Reading n, seen (u ++ w) x = seen u x ++ seen w (run u x) := by
  induction u with
  | nil => intro x; rfl
  | cons s u ih => intro x; rw [List.cons_append, seen, ih, seen, List.append_assoc]; rfl

/-- the moments of one strip, in turn -/
def ofStrip (a : Fin n) (F : List (Place n)) : List (Bool × Bool) := (F.filter fun m => m.1 = a).map Prod.snd

theorem ofStrip_step (s : Step n (Movers.many n)) (y : Reading n) (a : Fin n) : ofStrip a (((List.finRange n).filter fun a => Met a s).map fun a => (a, y a)) = if Met a s then [y a] else [] := by
  have key : ∀ L : List (Fin n), L.Nodup → ofStrip a (L.map fun a => ((a, y a) : Place n)) = if a ∈ L then [y a] else [] := fun L => by
    induction L with
    | nil => intro _; rfl
    | cons b L ih =>
      intro nd; obtain ⟨nb, nd'⟩ := List.nodup_cons.1 nd
      have := ih nd'
      by_cases h : b = a
      · subst h; simp only [ofStrip, List.map_cons, List.filter_cons] at this ⊢; simp [nb] at this ⊢; exact this
      · simp only [ofStrip, List.map_cons, List.filter_cons] at this ⊢; simp [h, Ne.symm h] at this ⊢; exact this
  rw [key _ ((List.nodup_finRange n).filter _)]; simp

/-- **(a) Two operations in a row that have no strip in common can change places.** The end is the same, and each strip has the same moments in the same order -/
theorem apart_change_places (u w : Run n) (s t : Step n (Movers.many n)) (h : ∀ a, ¬ (Met a s ∧ Met a t)) (x : Reading n) :
    run (u ++ s :: t :: w) x = run (u ++ t :: s :: w) x ∧ ∀ a, ofStrip a (seen (u ++ s :: t :: w) x) = ofStrip a (seen (u ++ t :: s :: w) x) := by
  have still : ∀ (s : Step n (Movers.many n)) a (y : Reading n), ¬ Met a s → Simple.step (Movers.mv n) s y a = y a := by
    rintro (b | c) a y h <;> simp only [Met, not_not] at h
    · exact if_neg h
    · exact congrArg y h
  have from_met : ∀ {s t : Step n (Movers.many n)}, (∀ a, ¬ (Met a s ∧ Met a t)) → ∀ a (y : Reading n), Met a t → Simple.step (Movers.mv n) t (Simple.step (Movers.mv n) s y) a = Simple.step (Movers.mv n) t y a := by
    rintro s (b | c) h a y m
    · have e := still s a y fun q => h a ⟨q, m⟩
      show (if a = b then turn (Simple.step (Movers.mv n) s y a) else Simple.step (Movers.mv n) s y a) = if a = b then turn (y a) else y a
      rw [e]
    · have m' : Met (Movers.mv n c a) (.inr c : Step n (Movers.many n)) := fun q => m ((Movers.mv n c).injective q)
      exact still s _ y fun q => h _ ⟨q, m'⟩
  have h' : ∀ a, ¬ (Met a t ∧ Met a s) := fun a q => h a q.symm
  have two : ∀ y : Reading n, Simple.step (Movers.mv n) t (Simple.step (Movers.mv n) s y) = Simple.step (Movers.mv n) s (Simple.step (Movers.mv n) t y) := fun y => by
    funext a
    by_cases mt : Met a t
    · rw [from_met h a y mt, still s a _ fun q => h a ⟨q, mt⟩]
    · rw [still t a _ mt]
      by_cases ms : Met a s
      · rw [from_met h' a y ms]
      · rw [still s a _ ms, still s a _ ms, still t a _ mt]
  have cut : ∀ (F G : List (Place n)) a, ofStrip a (F ++ G) = ofStrip a F ++ ofStrip a G := fun F G a => by simp [ofStrip]
  constructor
  · simp only [run, Simple.steps, List.foldl_append, List.foldl_cons]; rw [two]
  · intro a
    rw [seen_two, seen_two, seen, seen, seen, seen, two]
    simp only [cut, ofStrip_step]
    by_cases ms : Met a s
    · have mt : ¬ Met a t := fun q => h a ⟨ms, q⟩
      simp only [ms, mt, if_true, if_false, List.nil_append]; rw [from_met h' a _ ms]
    · by_cases mt : Met a t
      · have e := from_met h a (run u x) mt; rw [two] at e
        simp only [ms, mt, if_true, if_false, List.nil_append]; rw [e]
      · simp [ms, mt]

/-! ## What is left when no order is kept -/

/-- a signal: a strip, which of its two outputs, and what it shows -/
abbrev Signal (n : ℕ) : Type := (Fin n × Bool) × Bool
/-- the signals of some moments. At each moment of a strip both of its outputs give one -/
def signals (F : List (Place n)) : List (Signal n) := F.flatMap fun m => [((m.1, true), shown true m.2), ((m.1, false), shown false m.2)]
/-- how many moments a strip has -/
def often (a : Fin n) (F : List (Place n)) : ℕ := F.countP fun m => m.1 = a

omit [Movers] in
theorem signals_count (F : List (Place n)) (a : Fin n) (i v : Bool) : (signals F).count ((a, i), v) = F.countP fun m => m.1 = a ∧ shown i m.2 = v := by
  induction F with
  | nil => rfl
  | cons m F ih =>
    rw [signals, List.flatMap_cons, List.count_append, ← signals, ih, List.countP_cons, add_comm]; congr 1
    obtain ⟨b, p, q⟩ := m
    by_cases h : b = a
    · subst h; cases i <;> cases v <;> cases p <;> cases q <;> simp [shown, List.count_cons]
    · have : ∀ c w, ¬ (((b, c), w) : Signal n) = ((a, i), v) := fun c w e => h (congrArg (fun z => z.1.1) e)
      simp [List.count_cons, h]

omit [Movers] in
/-- the amplitude and the number of moments, from how often each output is found marked -/
theorem comes_counts (F : List (Place n)) (a : Fin n) : comes F a = (2 * (F.countP fun m => m.1 = a ∧ shown true m.2 = true : ℕ) - often a F : ℂ) + (2 * (F.countP fun m => m.1 = a ∧ shown false m.2 = true : ℕ) - often a F) * I := by
  induction F with
  | nil => simp [comes, often]
  | cons m F ih =>
    rw [comes_cons, Pi.add_apply, ih, often, often, List.countP_cons, List.countP_cons, List.countP_cons, Pi.single_apply]
    obtain ⟨b, p, q⟩ := m
    by_cases h : b = a
    · subst h; cases p <;> cases q <;> simp [shown, val] <;> ring
    · simp [h, Ne.symm h]

omit [Movers] in
theorem marked_or_not (F : List (Place n)) (a : Fin n) (i : Bool) : (F.countP fun m => m.1 = a ∧ shown i m.2 = true) + (F.countP fun m => m.1 = a ∧ shown i m.2 = false) = often a F := by
  induction F with
  | nil => rfl
  | cons m F ih =>
    rw [often, List.countP_cons, List.countP_cons, List.countP_cons, ← often, ← ih]
    by_cases h : m.1 = a <;> rcases hs : shown i m.2 with _ | _ <;> simp [h, hs] <;> omega

omit [Movers] in
/-- **(b) The signals are the same but for their order exactly when the amplitude is the same and each strip has as many moments** -/
theorem what_the_signals_tell (F G : List (Place n)) : (signals F).Perm (signals G) ↔ comes F = comes G ∧ ∀ a, often a F = often a G := by
  constructor
  · intro h
    have c : ∀ a i v, (F.countP fun m => m.1 = a ∧ shown i m.2 = v) = G.countP fun m => m.1 = a ∧ shown i m.2 = v := fun a i v => by
      rw [← signals_count, ← signals_count]; exact h.count_eq _
    have o : ∀ a, often a F = often a G := fun a => by rw [← marked_or_not F a true, ← marked_or_not G a true, c, c]
    exact ⟨funext fun a => by rw [comes_counts, comes_counts, c, c, o], o⟩
  · rintro ⟨h, o⟩
    refine List.perm_iff_count.2 fun ⟨⟨a, i⟩, v⟩ => ?_
    have e := congrFun h a
    rw [comes_counts, comes_counts, o] at e
    have r := congrArg Complex.re e; have j := congrArg Complex.im e
    simp at r j
    have t : ∀ i, (F.countP fun m => m.1 = a ∧ shown i m.2 = true) = G.countP fun m => m.1 = a ∧ shown i m.2 = true := by
      rintro (_ | _)
      · simpa using (by exact_mod_cast j : (F.countP fun m => decide (m.1 = a) && shown false m.2) = G.countP fun m => decide (m.1 = a) && shown false m.2)
      · simpa using (by exact_mod_cast r : (F.countP fun m => decide (m.1 = a) && shown true m.2) = G.countP fun m => decide (m.1 = a) && shown true m.2)
    rw [signals_count, signals_count]
    cases v
    · have := marked_or_not F a i; have := marked_or_not G a i; have := t i; have := o a; omega
    · exact t i

/-- a device: some conditions, one to begin with, and what each signal does -/
structure Device (n : ℕ) where
  Cond : Type
  first : Cond
  gets : Cond → Signal n → Cond
/-- how a run leaves it -/
def Device.after (D : Device n) (w : Run n) (x : Reading n) : D.Cond := (signals (seen w x)).foldl D.gets D.first
/-- it keeps no trace of the order: runs whose signals differ in their order alone leave it the same -/
def Device.NoTrace (D : Device n) : Prop := ∀ (w w' : Run n) (x x' : Reading n), (signals (seen w x)).Perm (signals (seen w' x')) → D.after w x = D.after w' x'

/-- **(c) So nothing tells more** than the amplitude, and how many moments each strip had -/
theorem nothing_tells_more (D : Device n) (h : D.NoTrace) (w w' : Run n) (x x' : Reading n) (a : own w (vec x) = own w' (vec x')) (o : ∀ a, often a (seen w x) = often a (seen w' x')) : D.after w x = D.after w' x' :=
  h _ _ _ _ ((what_the_signals_tell _ _).2 ⟨by rw [comes_seen, comes_seen, a], o⟩)

/-- **(d) One run after another:** the amplitudes add, and so do the numbers of moments -/
theorem one_after_the_other (u w : Run n) (x : Reading n) : own (u ++ w) (vec x) = own u (vec x) + own w (vec (run u x)) ∧ ∀ a, often a (seen (u ++ w) x) = often a (seen u x) + often a (seen w (run u x)) :=
  ⟨by rw [← comes_seen, seen_two, comes_two, comes_seen, comes_seen], fun a => by rw [seen_two]; exact List.countP_append⟩

/-- the device that keeps the first signal -/
def keepsFirst (n : ℕ) : Device n := ⟨Option (Signal n), none, fun c s => some (c.getD s)⟩
/-- the device that counts the moments at which a strip's two outputs show the same -/
def countsAlike (n : ℕ) : Device n := ⟨Option Bool × ℕ, (none, 0), fun c s => match c.1 with
  | none => (some s.2, c.2)
  | some v => (none, if v = s.2 then c.2 + 1 else c.2)⟩

/-- **(e) That no trace is kept can't be left out.** A device that keeps the first signal tells two full rounds of a strip apart that begin at different places. One that counts how often a strip's outputs show the same tells two runs of an occupant apart. The signals are the same each time but for their order -/
theorem traces_tell_more : (∃ (w : Run 1) (x x' : Reading 1), (signals (seen w x)).Perm (signals (seen w x')) ∧ (keepsFirst 1).after w x ≠ (keepsFirst 1).after w x') ∧
    ∀ c, Movers.mv 2 c = Equiv.swap 0 1 → ∃ (w w' : Run 2) (x : Reading 2), (∀ y, run w y = y ∧ run w' y = y) ∧ (signals (seen w x)).Perm (signals (seen w' x)) ∧ own w (vec x) = ![2 + 2 * I, 2 + 2 * I] ∧ often 0 (seen w x) = 8 ∧ often 1 (seen w x) = 4 ∧
      ((countsAlike 2).after w x).2 = 10 ∧ ((countsAlike 2).after w' x).2 = 6 := by
  constructor
  · let A : Step 1 (Movers.many 1) := .inl 0
    have f : List.finRange 1 = [0] := rfl
    have a0 : Met (0 : Fin 1) A := by simp [Met, A]
    have sA : ∀ y : Reading 1, Simple.step (Movers.mv 1) A y = ![turn (y 0)] := fun y => by funext a; fin_cases a; simp [Simple.step, A]
    have e1 : seen [A, A, A, A] (fun _ => (true, true)) = [(0, (false, true)), (0, (false, false)), (0, (true, false)), (0, (true, true))] := by
      simp only [seen, f, List.filter_cons, List.filter_nil, a0, sA]; simp [turn]
    have e2 : seen [A, A, A, A] (fun _ => (false, false)) = [(0, (true, false)), (0, (true, true)), (0, (false, true)), (0, (false, false))] := by
      simp only [seen, f, List.filter_cons, List.filter_nil, a0, sA]; simp [turn]
    refine ⟨[A, A, A, A], fun _ => (true, true), fun _ => (false, false), by rw [e1, e2]; decide, ?_⟩
    rw [Device.after, Device.after, e1, e2]
    have h : ∀ l : List (Signal 1), l.foldl (keepsFirst 1).gets (keepsFirst 1).first = l.head? := fun l => by
      have k : ∀ (l : List (Signal 1)) (s : Signal 1), l.foldl (keepsFirst 1).gets (some s : Option (Signal 1)) = (some s : Option (Signal 1)) := fun l => by
        induction l with
        | nil => exact fun _ => rfl
        | cons b l ih => exact fun s => ih s
      cases l with
      | nil => rfl
      | cons b l => exact k l b
    rw [h, h]; intro q
    have q' : (some ((0, true), false) : Option (Signal 1)) = some ((0, true), true) := q
    exact absurd q' (by decide)
  · intro c hc
    let S : Step 2 (Movers.many 2) := .inr c
    let A : Step 2 (Movers.many 2) := .inl 0
    have f : List.finRange 2 = [0, 1] := rfl
    have m : Met 0 S ∧ Met 1 S := by simp [Met, S, hc]
    have a0 : Met (0 : Fin 2) A ∧ ¬ Met (1 : Fin 2) A := by simp [Met, A]
    have sS : ∀ y : Reading 2, Simple.step (Movers.mv 2) S y = ![y 1, y 0] := fun y => by funext a; fin_cases a <;> simp [Simple.step, S, hc]
    have sA : ∀ y : Reading 2, Simple.step (Movers.mv 2) A y = ![turn (y 0), y 1] := fun y => by funext a; fin_cases a <;> simp [Simple.step, A]
    have e1 : seen [A, A, S, S, A, A, S, S] (fun _ => (true, true)) = [(0, (false, true)), (0, (false, false)), (0, (true, true)), (1, (false, false)), (0, (false, false)), (1, (true, true)), (0, (true, false)), (0, (true, true)), (0, (true, true)), (1, (true, true)), (0, (true, true)), (1, (true, true))] := by
      simp only [seen, f, List.filter_cons, List.filter_nil, m, a0, sS, sA]; simp [turn]
    have e2 : seen [A, S, S, A, A, S, S, A] (fun _ => (true, true)) = [(0, (false, true)), (0, (true, true)), (1, (false, true)), (0, (false, true)), (1, (true, true)), (0, (false, false)), (0, (true, false)), (0, (true, true)), (1, (true, false)), (0, (true, false)), (1, (true, true)), (0, (true, true))] := by
      simp only [seen, f, List.filter_cons, List.filter_nil, m, a0, sS, sA]; simp [turn]
    refine ⟨[A, A, S, S, A, A, S, S], [A, S, S, A, A, S, S, A], fun _ => (true, true), fun y => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h4 : ∀ p : Bool × Bool, turn (turn (turn (turn p))) = p := by decide
      constructor <;> simp only [run, Simple.steps, List.foldl_cons, List.foldl_nil, sS, sA] <;> funext a <;> fin_cases a <;> simp [h4]
    · rw [e1, e2]; decide
    · rw [← comes_seen, e1]; funext a; fin_cases a <;> simp [comes, val] <;> ring
    · rw [e1]; decide
    · rw [e1]; decide
    · rw [Device.after, e1]; decide
    · rw [Device.after, e2]; decide

/-! ## Every superposition -/

/-- **every list of configurations has a closed run with its amplitude,** but for the factor `2 + 2 i` -/
theorem every_list (hn : 2 ≤ n) (ex : ∀ a b : Fin n, a ≠ b → ∃ c, Movers.mv n c = Equiv.swap a b) (P : Fam n) (x : Reading n) : ∃ w : Run n, (∀ y, run w y = y) ∧ own w (vec x) = (2 + 2 * I : ℂ) • num P := by
  let c : Fin n := ⟨0, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g : GaussianInt, GaussianInt.toComplex g * val (x c) = 1 + I := by
    have go : ∀ p : Bool × Bool, ∃ g : GaussianInt, GaussianInt.toComplex g * val p = 1 + I := by
      rintro ⟨a, b⟩
      cases a <;> cases b
      · exact ⟨⟨-1, 0⟩, by simp [GaussianInt.toComplex_def, val]; ring⟩
      · exact ⟨⟨0, -1⟩, by simp [GaussianInt.toComplex_def, val]; linear_combination -I_sq⟩
      · exact ⟨⟨0, 1⟩, by simp [GaussianInt.toComplex_def, val]; linear_combination -I_sq⟩
      · exact ⟨⟨1, 0⟩, by simp [GaussianInt.toComplex_def, val]⟩
    exact go _
  have unit : ∀ p : Bool × Bool, ∃ u : GaussianInt, val p = GaussianInt.toComplex u * (1 + I) := by
    rintro ⟨a, b⟩
    cases a <;> cases b
    · exact ⟨⟨-1, 0⟩, by simp [GaussianInt.toComplex_def, val]; ring⟩
    · exact ⟨⟨0, 1⟩, by simp [GaussianInt.toComplex_def, val]; linear_combination -I_sq⟩
    · exact ⟨⟨0, -1⟩, by simp [GaussianInt.toComplex_def, val]; linear_combination I_sq⟩
    · exact ⟨⟨1, 0⟩, by simp [GaussianInt.toComplex_def, val]⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n → GaussianInt, ∀ r, num P r = GaussianInt.toComplex (v r) * (1 + I) := by
    induction P with
    | nil => exact ⟨0, fun r => by simp [num]⟩
    | cons y P ih =>
      obtain ⟨v, hv⟩ := ih; choose u hu using fun r => unit (y r)
      refine ⟨fun r => u r + v r, fun r => ?_⟩
      have : num (y :: P) r = vec y r + num P r := by simp [num]
      rw [this, hv, show vec y r = val (y r) from rfl, hu, map_add, add_mul]
  obtain ⟨w, h, e⟩ := one_occupant_own hn ex (of fun r s => if s = c then v r * g else 0)
  refine ⟨w, fun y => ?_, ?_⟩
  · have one : ∀ p q : Bool × Bool, val p = val q → p = q := by
      rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [val, Complex.ext_iff] <;> norm_num
    have k := vec_run w y; rw [h, one_mulVec] at k
    exact funext fun r => one _ _ (congrFun k r)
  rw [e]; congr 1; funext r
  have q : (cx (of fun r s => if s = c then v r * g else 0) *ᵥ vec x) r = GaussianInt.toComplex (v r) * (GaussianInt.toComplex g * val (x c)) := by
    rw [mulVec, dotProduct, Finset.sum_eq_single c (fun s _ hs => by simp [cx, hs]) (by simp)]
    simp [cx, vec, mul_assoc]
  rw [q, hg, hv]

/-! ## Counting, moment by moment -/

/-- in how many outputs the moments agree with the configuration `e` -/
def agreeing (e : Reading n) (F : List (Place n)) : ℕ := (F.map fun m => (shown true m.2 == shown true (e m.1)).toNat + (shown false m.2 == shown false (e m.1)).toNat).sum
/-- every output turned over -/
def turnedOver (e : Reading n) : Reading n := fun a => (!(e a).1, !(e a).2)

omit [Movers] in
/-- **The count of agreeing outputs is the inner product,** and one for each moment -/
theorem agreeing_is (e : Reading n) (F : List (Place n)) : (agreeing e F : ℝ) = F.length + (star (vec e) ⬝ᵥ comes F).re / 2 ∧
    ((agreeing e F : ℝ) - agreeing (turnedOver e) F) / 2 = (star (vec e) ⬝ᵥ comes F).re / 2 := by
  have one : ∀ p q : Bool × Bool, (((shown true q == shown true p).toNat + (shown false q == shown false p).toNat : ℕ) : ℝ) = 1 + (star (val p) * val q).re / 2 := by
    rintro ⟨a, b⟩ ⟨c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> simp [shown, val] <;> norm_num
  have all : ∀ (e : Reading n), (agreeing e F : ℝ) = F.length + (star (vec e) ⬝ᵥ comes F).re / 2 := fun e => by
    induction F with
    | nil => simp [agreeing, comes]
    | cons m F ih =>
      have : agreeing e (m :: F) = ((shown true m.2 == shown true (e m.1)).toNat + (shown false m.2 == shown false (e m.1)).toNat) + agreeing e F := by simp [agreeing]
      rw [this, Nat.cast_add, one, ih, comes_cons, dotProduct_add, dotProduct_single, Complex.add_re, List.length_cons]
      push_cast; simp only [Pi.star_apply, vec]; ring
  refine ⟨all e, ?_⟩
  have m : vec (turnedOver e) = - vec e := by
    funext a; rcases h : e a with ⟨p, q⟩; cases p <;> cases q <;> simp [vec, turnedOver, val, h] <;> ring
  rw [all, all, m, star_neg, neg_dotProduct, Complex.neg_re]; ring

omit [Movers] in
/-- **What a comparison can tell of some moments.** Differences of the counts tell the amplitude and no more. The counts themselves tell how many moments there were besides. Two opposite moments of a strip change no difference. And no number that is never below nought, adds up, and is the same where the differences are the same, is anything but nought -/
theorem what_counts_tell :
    (∀ F G : List (Place n), (∀ e e' : Reading n, (agreeing e F : ℝ) - agreeing e' F = agreeing e G - agreeing e' G) ↔ comes F = comes G) ∧
    (0 < n → ∀ F G : List (Place n), (∀ e : Reading n, agreeing e F = agreeing e G) ↔ comes F = comes G ∧ F.length = G.length) ∧
    (∀ (F : List (Place n)) (s : Fin n) (x : Bool × Bool), comes (F ++ [(s, x), (s, turn (turn x))]) = comes F) ∧
    ∀ q : List (Place n) → ℝ, (∀ F G, comes F = comes G → q F = q G) → (∀ F, 0 ≤ q F) → (∀ F G, q (F ++ G) = q F + q G) → ∀ F, q F = 0 := by
  have told : ∀ F G : List (Place n), (∀ e e' : Reading n, (agreeing e F : ℝ) - agreeing e' F = agreeing e G - agreeing e' G) ↔ comes F = comes G := fun F G => by
    constructor
    · intro h; funext a
      have d : ∀ (p q : Bool × Bool), ((star (val p) - star (val q)) * comes F a).re = ((star (val p) - star (val q)) * comes G a).re := fun p q => by
        have k := h (Function.update (fun _ => (true, true)) a p) (Function.update (fun _ => (true, true)) a q)
        rw [(agreeing_is _ F).1, (agreeing_is _ F).1, (agreeing_is _ G).1, (agreeing_is _ G).1] at k
        have v : ∀ H : List (Place n), (star (vec (Function.update (fun _ => (true, true)) a p)) ⬝ᵥ comes H).re - (star (vec (Function.update (fun _ => (true, true)) a q)) ⬝ᵥ comes H).re = ((star (val p) - star (val q)) * comes H a).re := fun H => by
          rw [← Complex.sub_re, ← sub_dotProduct, dotProduct, Finset.sum_eq_single a]
          · simp [vec]
          · intro b _ hb; simp [vec, hb]
          · simp
        rw [← v F, ← v G]; linarith
      have r := d (true, true) (false, true); have i := d (true, true) (true, false)
      simp [val] at r i
      exact Complex.ext (by linarith) (i.resolve_right (by norm_num))
    · intro h e e'; rw [(agreeing_is _ F).1, (agreeing_is _ F).1, (agreeing_is _ G).1, (agreeing_is _ G).1, h]; ring
  refine ⟨told, fun _ F G => ⟨fun h => ?_, fun ⟨h, l⟩ e => ?_⟩, comes_cancels, fun q same least adds F => ?_⟩
  · have c := (told F G).1 fun e e' => by rw [h, h]
    refine ⟨c, ?_⟩
    have := h fun _ => (true, true)
    have k : (agreeing (fun _ => (true, true)) F : ℝ) = agreeing (fun _ => (true, true)) G := by rw [this]
    rw [(agreeing_is _ F).1, (agreeing_is _ G).1, c] at k; exact_mod_cast (add_right_cancel k)
  · have : (agreeing e F : ℝ) = agreeing e G := by rw [(agreeing_is _ F).1, (agreeing_is _ G).1, h, l]
    exact_mod_cast this
  · have z : q [] = 0 := by have := adds [] []; simp at this; exact this
    have one : ∀ m : Place n, q [m] = 0 := fun ⟨s, x⟩ => by
      have a := adds [(s, x)] [(s, turn (turn x))]
      have b := same ([] ++ [(s, x), (s, turn (turn x))]) [] (comes_cancels [] s x)
      simp only [List.nil_append, List.cons_append] at a b
      have := least [(s, x)]; have := least [(s, turn (turn x))]; linarith
    induction F with
    | nil => exact z
    | cons m F ih => rw [← List.singleton_append, adds, one, ih, add_zero]

/-! ## Two systems apart -/

omit [Movers] in
/-- **one strip of the first and one of the second,** each with moments of its own. Over all the pairs of a moment of the one and a moment of the other, the strip of the pair comes to the product of the two numbers, whatever the relation `g` of the references -/
theorem pairs_of_moments (g : ℕ) (X Y : List (Bool × Bool)) : ((X.map fun x => (Y.map fun y => val (turn^[g + upTo y] x)).sum).sum) = I ^ g / (1 + I) * (number X * number Y) := by
  have b : ∀ x y : Bool × Bool, val (turn^[g + upTo y] x) = I ^ g / (1 + I) * (val x * val y) := fun x y => both_val g (fun _ : Fin 1 => x) (fun _ : Fin 1 => y) 0 0
  have row : ∀ x, (Y.map fun y => val (turn^[g + upTo y] x)).sum = I ^ g / (1 + I) * (val x * number Y) := fun x => by
    induction Y with
    | nil => simp [number]
    | cons y Y ih => rw [List.map_cons, List.sum_cons, ih, b, number_cons]; ring
  induction X with
  | nil => simp [number]
  | cons x X ih => rw [List.map_cons, List.sum_cons, ih, row, number_cons]; ring

omit [Movers] in
/-- **Two systems prepared apart,** strip by strip. (a) The numbers of the pairs are the product, but for one factor. (b) No table at all, also one that joins the two systems, gives other sizes for another relation of the references. (c) Tables on the one and on the other give the product of the sizes -/
theorem prepared_apart {m n : ℕ} (X : Fin m → List (Bool × Bool)) (Y : Fin n → List (Bool × Bool)) :
    let both := fun (g : ℕ) (p : Fin m × Fin n) => (((X p.1).map fun x => ((Y p.2).map fun y => val (turn^[g + upTo y] x)).sum).sum)
    (∀ g p, both g p = I ^ g / (1 + I) * (number (X p.1) * number (Y p.2))) ∧
    (∀ {α : Type} (M : Matrix α (Fin m × Fin n) ℂ) (a : α) (g g' : ℕ), normSq ((M *ᵥ both g) a) = normSq ((M *ᵥ both g') a)) ∧
    ∀ {α β : Type} (A : Matrix α (Fin m) ℂ) (B : Matrix β (Fin n) ℂ) (a : α) (b : β) (g : ℕ),
      2 * normSq (((of fun (p : α × β) (q : Fin m × Fin n) => A p.1 q.1 * B p.2 q.2) *ᵥ both g) (a, b)) = normSq ((A *ᵥ fun i => number (X i)) a) * normSq ((B *ᵥ fun j => number (Y j)) b) := by
  intro both
  have h : ∀ g, both g = (I ^ g / (1 + I)) • fun p : Fin m × Fin n => number (X p.1) * number (Y p.2) := fun g => funext fun p => pairs_of_moments g _ _
  refine ⟨fun g p => pairs_of_moments g _ _, fun M a g g' => ?_, fun A B a b g => ?_⟩
  · rw [h g, h g', mulVec_smul, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, size_I, size_I]
  · have k : ((of fun (p : _ × _) (q : Fin m × Fin n) => A p.1 q.1 * B p.2 q.2) *ᵥ fun p : Fin m × Fin n => number (X p.1) * number (Y p.2)) (a, b) = (A *ᵥ fun i => number (X i)) a * (B *ᵥ fun j => number (Y j)) b := by
      simp only [mulVec, dotProduct, of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h, mulVec_smul, Pi.smul_apply, smul_eq_mul, size_I, k, normSq_mul]; ring

end Minimal.Stages.Own
#print axioms Minimal.Stages.Own.prepared_apart
#print axioms Minimal.Stages.Own.comes_seen
#print axioms Minimal.Stages.Own.apart_change_places
#print axioms Minimal.Stages.Own.what_the_signals_tell
#print axioms Minimal.Stages.Own.nothing_tells_more
#print axioms Minimal.Stages.Own.one_after_the_other
#print axioms Minimal.Stages.Own.traces_tell_more
#print axioms Minimal.Stages.Own.every_list
#print axioms Minimal.Stages.Own.agreeing_is
#print axioms Minimal.Stages.Own.what_counts_tell
#print axioms Minimal.Stages.Own.pairs_of_moments
