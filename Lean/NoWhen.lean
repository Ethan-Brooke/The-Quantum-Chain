/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import PaperRun

/-!
**What is left of a run when nothing keeps a trace of when.**
A run goes through its moments. At each moment each output of each strip stands marked or not, and it may touch an apparatus: one output at a time. So a run touches it with a list of touches.
1. Forget the order of the touches. What is left is the amplitude and the number of moments, no more and no less.
2. So any apparatus at all on which the order leaves no trace ends alike for two runs of one amplitude and one number of moments.
3. A clock that goes on by one for each output that agrees is such an apparatus. It shows the whole score of the run, and each of its ticks can be taken back.
4. That the order leaves no trace is not to be had from the rules: an apparatus that keeps the first touch tells two runs apart that have the same touches.
5. One output at a time is needed too: an apparatus that is touched by both outputs of a strip at once tells two runs apart that have one amplitude.
-/
set_option autoImplicit false
open Matrix Complex

namespace Minimal.Stages.When
open Simple (turn val Step)
variable {n : ℕ}

/-- a touch: which strip, which of its two outputs, and whether it stands marked -/
abbrev Touch (n : ℕ) : Type := (Fin n × Bool) × Bool
/-- how an output stands -/
def out (x : Reading n) (a : Fin n) (first : Bool) : Bool := if first then (x a).1 else (x a).2

/-- the touches of one moment, one output at a time -/
def touches1 (x : Reading n) : List (Touch n) := (List.finRange n).flatMap fun a => [((a, true), out x a true), ((a, false), out x a false)]
/-- the touches of all the moments of a run -/
def touches (F : Fam n) : List (Touch n) := F.flatMap touches1

/-- at how many moments that output stands marked -/
def often (F : Fam n) (a : Fin n) (first : Bool) : ℕ := F.countP fun x => out x a first

theorem count1 (x : Reading n) (a : Fin n) (t v : Bool) : (touches1 x).count ((a, t), v) = if out x a t = v then 1 else 0 := by
  rw [touches1, List.count_flatMap]
  have e : ∀ b : Fin n, ((List.count ((a, t), v)) ∘ fun b => [((b, true), out x b true), ((b, false), out x b false)]) b = if b = a then (if out x a t = v then 1 else 0) else 0 := fun b => by
    by_cases h : b = a
    · subst h; cases t <;> simp [List.count_cons]
    · simp [List.count_cons, h]
  rw [List.map_congr_left fun b _ => e b, ← Fin.sum_univ_def]; simp

theorem count_all (F : Fam n) (a : Fin n) (t : Bool) : (touches F).count ((a, t), true) = often F a t ∧ (touches F).count ((a, t), false) + often F a t = F.length := by
  induction F with
  | nil => simp [touches, often]
  | cons x F ih =>
    have c : ∀ v, (touches (x :: F)).count ((a, t), v) = (if out x a t = v then 1 else 0) + (touches F).count ((a, t), v) := fun v => by rw [touches, List.flatMap_cons, List.count_append, count1]; rfl
    have o : often (x :: F) a t = often F a t + if out x a t = true then 1 else 0 := by rw [often, List.countP_cons]; rfl
    rw [c, c, o, List.length_cons]
    cases h : out x a t <;> simp <;> omega

/-- the number of a run, from how often each output stands marked -/
theorem num_is_often (F : Fam n) (a : Fin n) : num F a = ((2 * often F a true - F.length : ℤ) : ℂ) + ((2 * often F a false - F.length : ℤ) : ℂ) * I := by
  induction F with
  | nil => simp [num, often]
  | cons x F ih =>
    have o : ∀ t, often (x :: F) a t = often F a t + if out x a t = true then 1 else 0 := fun t => by rw [often, List.countP_cons]; rfl
    have c : num (x :: F) a = val (x a) + num F a := by simp [num, vec]
    rw [c, ih, o, o, List.length_cons]
    rcases h : x a with ⟨p, q⟩
    cases p <;> cases q <;> simp [out, h, val] <;> ring

/-- **1. Forget the order, and what is left is the amplitude and the number of moments.** Two runs have the same touches in some order exactly when they have one amplitude and one number of moments -/
theorem what_is_left (hn : 0 < n) (F G : Fam n) : (touches F).Perm (touches G) ↔ num F = num G ∧ F.length = G.length := by
  constructor
  · intro p
    have k : ∀ a t, often F a t = often G a t := fun a t => by rw [← (count_all F a t).1, ← (count_all G a t).1, p.count_eq]
    have l : F.length = G.length := by rw [← (count_all F ⟨0, hn⟩ true).2, ← (count_all G ⟨0, hn⟩ true).2, p.count_eq, k]
    exact ⟨funext fun a => by rw [num_is_often, num_is_often, k, k, l], l⟩
  · rintro ⟨h, l⟩
    have k : ∀ a t, often F a t = often G a t := fun a t => by
      have e := congrFun h a
      rw [num_is_often, num_is_often, l] at e
      have r := congrArg Complex.re e; have i := congrArg Complex.im e
      simp only [add_re, add_im, mul_re, mul_im, intCast_re, intCast_im, I_re, I_im, mul_zero, mul_one, zero_add, add_zero, sub_zero, zero_mul] at r i
      have r' : (2 * often F a true - G.length : ℤ) = 2 * often G a true - G.length := by exact_mod_cast r
      have i' : (2 * often F a false - G.length : ℤ) = 2 * often G a false - G.length := by exact_mod_cast i
      cases t <;> omega
    refine List.perm_iff_count.2 ?_
    rintro ⟨⟨a, t⟩, v⟩
    cases v
    · have := (count_all F a t).2; have := (count_all G a t).2; have := k a t; omega
    · rw [(count_all F a t).1, (count_all G a t).1, k]

/-! ## 2. Any apparatus -/

/-- an apparatus: how it stands, and what each touch does to it. A touch knows its strip, its output and how that stands. It does not know the moment -/
structure Apparatus (n : ℕ) where
  How : Type
  start : How
  touched : Touch n → How → How
/-- how it stands after a run -/
def Apparatus.after (M : Apparatus n) (F : Fam n) : M.How := (touches F).foldl (fun s t => M.touched t s) M.start
/-- the moments of a run from a reading, one after each step or exchange -/
def moments [Movers] (w : Run n) (x : Reading n) : Fam n := w.inits.tail.map fun u => run u x
/-- **the order leaves no trace:** where two runs touch it alike but for the order, it ends the same -/
def Apparatus.NoTraceOfWhen [Movers] (M : Apparatus n) : Prop := ∀ (w w' : Run n) (x x' : Reading n), (touches (moments w x)).Perm (touches (moments w' x')) → M.after (moments w x) = M.after (moments w' x')

/-- **2. No apparatus tells more.** If the order leaves no trace on it, it ends the same after any two runs of one amplitude and one number of moments -/
theorem Apparatus.no_more [Movers] (hn : 0 < n) (M : Apparatus n) (h : M.NoTraceOfWhen) (w w' : Run n) (x x' : Reading n)
    (a : num (moments w x) = num (moments w' x')) (l : w.length = w'.length) : M.after (moments w x) = M.after (moments w' x') :=
  h w w' x x' ((what_is_left hn _ _).2 ⟨a, by simp [moments, l]⟩)

/-! ## 3. A clock that counts -/

/-- one touch of the clock -/
def tick (h : ℕ) (e : Reading n) (t : Touch n) (s : ZMod h) : ZMod h := if t.2 = out e t.1.1 t.1.2 then s + 1 else s

/-- a clock of `h` places. It goes on by one when the output that touches it agrees with `e` -/
def counter (h : ℕ) (e : Reading n) : Apparatus n where
  How := ZMod h
  start := 0
  touched t s := if t.2 = out e t.1.1 t.1.2 then s + 1 else s

/-- each touch of the clock can be taken back -/
theorem counter_back (h : ℕ) (e : Reading n) (t : Touch n) : Function.Bijective ((counter h e).touched t) := by
  by_cases q : t.2 = out e t.1.1 t.1.2
  · have : (counter h e).touched t = fun s : ZMod h => s + 1 := by funext s; exact if_pos q
    rw [this]; exact (Equiv.addRight (1 : ZMod h)).bijective
  · have : (counter h e).touched t = id := by funext s; exact if_neg q
    rw [this]; exact Function.bijective_id

/-- and any two touches of it may be done in either order -/
theorem counter_commutes (h : ℕ) (e : Reading n) (t u : Touch n) (s : (counter h e).How) : (counter h e).touched t ((counter h e).touched u s) = (counter h e).touched u ((counter h e).touched t s) := by
  show tick h e t (tick h e u s) = tick h e u (tick h e t s)
  unfold tick; by_cases a : t.2 = out e t.1.1 t.1.2 <;> by_cases b : u.2 = out e u.1.1 u.1.2 <;> simp [a, b] <;> rfl

/-- what agrees with `e`, added up over the moments -/
def total (e : Reading n) (F : Fam n) : ℕ := (F.map (alike e)).sum

theorem counts (h : ℕ) (e : Reading n) (L : List (Touch n)) (s : ZMod h) : L.foldl (fun s t => tick h e t s) s = s + ((L.countP fun t => t.2 = out e t.1.1 t.1.2 : ℕ) : ZMod h) := by
  induction L generalizing s with
  | nil => simp
  | cons t L ih =>
    rw [List.foldl_cons, ih, List.countP_cons, tick]
    by_cases q : t.2 = out e t.1.1 t.1.2
    · simp only [q, if_true, decide_true]; push_cast; ring
    · simp only [q, if_false, decide_false]; simp

theorem total_is (e : Reading n) (F : Fam n) : (touches F).countP (fun t => t.2 = out e t.1.1 t.1.2) = total e F := by
  induction F with
  | nil => simp [touches, total]
  | cons x F ih =>
    have c : (touches1 x).countP (fun t => t.2 = out e t.1.1 t.1.2) = alike e x := by
      rw [touches1, List.countP_flatMap, ← Fin.sum_univ_def, alike]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Function.comp, List.countP_cons, List.countP_nil, out]
      cases (x a).1 <;> cases (x a).2 <;> cases (e a).1 <;> cases (e a).2 <;> simp
    rw [touches, List.flatMap_cons, List.countP_append, c, show F.flatMap touches1 = touches F from rfl, ih, total, total, List.map_cons, List.sum_cons]

/-- **3. A clock takes in the whole run.** It shows everything that agrees with `e` at any moment, added up. The order leaves no trace on it -/
theorem a_clock_takes_it_in (h : ℕ) (e : Reading n) (F : Fam n) : (counter h e).after F = ((total e F : ℕ) : ZMod h) := by
  have := counts h e (touches F) 0
  rw [total_is, zero_add] at this; exact this

theorem clock_no_trace [Movers] (h : ℕ) (e : Reading n) : (counter h e).NoTraceOfWhen := fun w w' x x' p => by
  rw [a_clock_takes_it_in, a_clock_takes_it_in, ← total_is, ← total_is, p.countP_eq]

/-- and with places enough it shows the number itself -/
theorem it_shows_it (h : ℕ) (e : Reading n) (F : Fam n) (big : total e F < h) : ZMod.val ((counter h e).after F : ZMod h) = total e F := by
  haveI : NeZero h := ⟨by omega⟩
  rw [a_clock_takes_it_in]; exact ZMod.val_cast_of_lt big

/-- **It does not matter when it is read.** After `m` times round and a part of the next, it shows between `m` and `m + 1` times what one round gives -/
theorem whenever_it_is_read (e : Reading n) (F : Fam n) (m r : ℕ) : m * total e F ≤ total e ((List.replicate m F).flatten ++ F.take r) ∧ total e ((List.replicate m F).flatten ++ F.take r) ≤ (m + 1) * total e F := by
  have a : ∀ A B : Fam n, total e (A ++ B) = total e A + total e B := fun A B => by simp [total]
  have b : total e (List.replicate m F).flatten = m * total e F := by
    induction m with
    | zero => simp [total]
    | succ m ih => rw [List.replicate_succ, List.flatten_cons, a, ih]; ring
  have c : total e (F.take r) + total e (F.drop r) = total e F := by rw [← a, List.take_append_drop]
  rw [a, b, add_mul, one_mul]; omega

/-! ## 4 and 5. What can't be left out -/

/-- an apparatus that keeps the first touch and is moved by no other -/
def keepsTheFirst (n : ℕ) : Apparatus n where
  How := Option (Touch n)
  start := none
  touched t s := s.or (some t)

/-- **4. That the order leaves no trace does not follow from the rules.** One strip goes once round, from two places. The touches are the same but for the order. The apparatus that keeps the first touch ends differently -/
theorem the_first_can_be_kept [Movers] : ∃ (w : Run 1) (x x' : Reading 1), (∀ y, run w y = y) ∧ (touches (moments w x)).Perm (touches (moments w x')) ∧ (keepsTheFirst 1).after (moments w x) ≠ (keepsTheFirst 1).after (moments w x') := by
  refine ⟨List.replicate 4 (.inl 0), fun _ => (true, true), fun _ => (false, false), ?_, ?_, ?_⟩
  · intro y; funext a; fin_cases a; rcases h : y 0 with ⟨p, q⟩; simp [run, Simple.steps, Simple.step, List.replicate, turn, h]
  · rw [what_is_left one_pos]
    refine ⟨?_, by simp [moments]⟩
    funext a; fin_cases a
    simp [moments, num, vec, run, Simple.steps, Simple.step, List.replicate, turn, val]
    try ring
  · simp [keepsTheFirst, Apparatus.after, moments, touches, touches1, out, run, Simple.steps, Simple.step, List.replicate, turn, List.finRange_succ]

/-- **What two outputs did together is a trace of when.** An apparatus keeps the last touch and counts the moments at which the two outputs of one strip stood alike -/
def countsPairs (n : ℕ) : Apparatus n where
  How := Option (Touch n) × ℕ
  start := (none, 0)
  touched t s := (some t, if t.1.2 = false ∧ s.1 = some ((t.1.1, true), t.2) then s.2 + 1 else s.2)

/-- **5. It must not know which touches came together.** Two strips, two runs of eight steps from one reading, both back where they began, the same amplitude, and touches that differ in their order alone. The apparatus that counts pairs ends differently -/
theorem pairs_tell_more [Movers] : ∃ (w w' : Run 2) (x : Reading 2), (∀ y, run w y = y) ∧ (∀ y, run w' y = y) ∧ (touches (moments w x)).Perm (touches (moments w' x)) ∧ (countsPairs 2).after (moments w x) ≠ (countsPairs 2).after (moments w' x) := by
  let o : Run 2 := [.inl 1, .inl 1]
  refine ⟨o ++ [.inl 0, .inl 0] ++ o ++ [.inl 0, .inl 0], [.inl 0] ++ o ++ [.inl 0, .inl 0] ++ o ++ [.inl 0], fun _ => (true, true), ?_, ?_, ?_, ?_⟩
  · intro y; funext a; fin_cases a
    · rcases h : y 0 with ⟨p, q⟩; simp [o, run, Simple.steps, Simple.step, List.replicate, turn, h]
    · rcases h : y 1 with ⟨p, q⟩; simp [o, run, Simple.steps, Simple.step, List.replicate, turn, h]
  · intro y; funext a; fin_cases a
    · rcases h : y 0 with ⟨p, q⟩; simp [o, run, Simple.steps, Simple.step, List.replicate, turn, h]
    · rcases h : y 1 with ⟨p, q⟩; simp [o, run, Simple.steps, Simple.step, List.replicate, turn, h]
  · rw [what_is_left two_pos]
    refine ⟨?_, by simp [moments, o]⟩
    funext a; fin_cases a <;> simp [o, moments, num, vec, run, Simple.steps, Simple.step, List.replicate, turn, val] <;> ring
  · intro h
    have k := congrArg Prod.snd h
    simp [o, countsPairs, Apparatus.after, moments, touches, touches1, out, run, Simple.steps, Simple.step, turn, List.finRange_succ] at k

/-! ## The clocks together tell all that is left -/

/-- **An apparatus whose touches may be done in either order keeps no trace of when** -/
theorem either_order_is_enough [Movers] (M : Apparatus n) (h : ∀ t u s, M.touched t (M.touched u s) = M.touched u (M.touched t s)) : M.NoTraceOfWhen := fun _ _ _ _ p => by
  haveI : RightCommutative fun (s : M.How) t => M.touched t s := ⟨fun s t u => h u t s⟩
  exact p.foldl_eq _

theorem total_sum (e : Reading n) (F : Fam n) : (total e F : ℤ) = ∑ a, ((if out e a true then (often F a true : ℤ) else F.length - often F a true) + (if out e a false then (often F a false : ℤ) else F.length - often F a false)) := by
  induction F with
  | nil => simp [total, often]
  | cons x F ih =>
    have c : (total e (x :: F) : ℤ) = alike e x + total e F := by simp [total]
    have o : ∀ a t, (often (x :: F) a t : ℤ) = often F a t + if out x a t = true then 1 else 0 := fun a t => by rw [often, List.countP_cons]; push_cast; rfl
    rw [c, ih, alike]; push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [o, o, List.length_cons]
    rcases hx : x a with ⟨p, q⟩; rcases he : e a with ⟨r, s⟩
    cases p <;> cases q <;> cases r <;> cases s <;> simp [out, hx, he] <;> ring

/-- **6. All that is left can be read.** If the clocks can't tell two runs apart, whatever `e` they are set to, the runs have one amplitude and one number of moments -/
theorem clocks_tell_it_all (hn : 0 < n) (F G : Fam n) : (∀ e, total e F = total e G) ↔ num F = num G ∧ F.length = G.length := by
  constructor
  · intro h
    have s : ∀ e, ((total e F : ℕ) : ℤ) = total e G := fun e => by rw [h]
    have l : F.length = G.length := by
      have a := s fun _ => (true, true); have b := s fun _ => (false, false)
      rw [total_sum, total_sum] at a b
      have c := congrArg₂ (· + ·) a b
      simp only [out, if_true, if_false, Bool.false_eq_true, ← Finset.sum_add_distrib] at c
      have d : ∀ H : Fam n, (∑ a : Fin n, ((often H a true : ℤ) + often H a false + (H.length - often H a true + (H.length - often H a false)))) = n * (2 * H.length) := fun H => by
        rw [Finset.sum_congr rfl fun a _ => show _ = (2 * H.length : ℤ) by ring]; simp
      rw [d, d] at c
      have := mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0) c
      omega
    refine ⟨funext fun a => ?_, l⟩
    have k : ∀ t, (often F a t : ℤ) = often G a t := fun t => by
      have p := s fun _ => (true, true)
      have q := s fun b => if b = a then (if t then (false, true) else (true, false)) else (true, true)
      rw [total_sum, total_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase (a := a) Finset.univ _ (Finset.mem_univ a)] at p q
      have r : ∀ H : Fam n, ∑ b ∈ Finset.univ.erase a, ((if out (fun b => if b = a then (if t then (false, true) else (true, false)) else (true, true)) b true then (often H b true : ℤ) else H.length - often H b true) + (if out (fun b => if b = a then (if t then (false, true) else (true, false)) else (true, true)) b false then (often H b false : ℤ) else H.length - often H b false)) = ∑ b ∈ Finset.univ.erase a, ((if out (fun _ : Fin n => (true, true)) b true then (often H b true : ℤ) else H.length - often H b true) + (if out (fun _ : Fin n => (true, true)) b false then (often H b false : ℤ) else H.length - often H b false)) := fun H =>
        Finset.sum_congr rfl fun b hb => by simp [out, Finset.ne_of_mem_erase hb]
      rw [r, r] at q
      cases t <;> simp [out] at p q <;> omega
    rw [num_is_often, num_is_often, k, k, l]
  · rintro h e
    have p := (what_is_left hn F G).2 h
    rw [← total_is, ← total_is, p.countP_eq]

end Minimal.Stages.When
#print axioms Minimal.Stages.When.what_is_left
#print axioms Minimal.Stages.When.Apparatus.no_more
#print axioms Minimal.Stages.When.counter_commutes
#print axioms Minimal.Stages.When.a_clock_takes_it_in
#print axioms Minimal.Stages.When.it_shows_it
#print axioms Minimal.Stages.When.whenever_it_is_read
#print axioms Minimal.Stages.When.the_first_can_be_kept
#print axioms Minimal.Stages.When.pairs_tell_more
#print axioms Minimal.Stages.When.either_order_is_enough
#print axioms Minimal.Stages.When.clocks_tell_it_all
