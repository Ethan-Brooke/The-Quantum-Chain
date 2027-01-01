/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language model Claude (Anthropic) under the author's direction.
-/
import ProofWords
import Common
import Paper
import PaperMore
import PaperRest
import PaperLast
import PaperRun
import PaperTrace
import PaperOwn
import PaperAsked
import PaperFree
import PaperPairs
import PaperPoints
import PaperRecords
import PaperRaw
import PaperWhere
import PaperSuccession
import PaperAfter
import PaperTwo
import PaperJoint
import PaperReturn
import PaperTraces
import PaperBorn
import PaperLoss
import PaperHalves
import PaperEvery

/-! Claim 2. The rules of the formal statement are those of the published files. Part (a) is proved from the definitions of the formal statement. -/

set_option autoImplicit false
open Matrix Complex
namespace Paper50.Bridge
open Minimal (everyExchange Page Line cross Stopped Moves told slid recs held)

variable {n : ℕ}

def page (c : System n) : Page n := ⟨c.strip, c.records⟩

def line : Op n → Line n ((n + 1) * (n + 1))
  | .step a => .hold (.inl a.succ)
  | .stepReference => .hold (.inl 0)
  | .swap a b => .hold (.inr (finProdFinEquiv (a, b)))
  | .query a q => .record (a, q)

def ofLine : Line n ((n + 1) * (n + 1)) → Op n
  | .hold (.inl i) => Fin.cases .stepReference (fun a => .step a) i
  | .hold (.inr j) => .swap (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  | .record o => .query o.1 o.2

theorem line_of (l : Line n ((n + 1) * (n + 1))) : line (ofLine l) = l := by
  rcases l with (i | j) | o
  · refine Fin.cases ?_ (fun a => ?_) i <;> rfl
  · exact congrArg (fun j => Line.hold (.inr j)) (finProdFinEquiv.apply_symm_apply j)
  · rfl

theorem page_inj {c d : System n} (h : page c = page d) : c = d := by
  cases c; cases d; simp only [page, Page.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

theorem rel_is (c : System n) (a : Fin n) : c.rel a = told (c.strip 0) (c.strip a.succ) := by
  unfold System.rel
  generalize c.strip a.succ = x; generalize c.strip 0 = r
  revert r x; decide

theorem next_place : ∀ r x : State, next^[phase (next (told r x)) + phase r] (false, false) = next x := by decide
theorem held_place : ∀ (p q : Bool) (r x : State), (p || q) = true →
    next^[phase (match p, q with
      | false, false => next (told r x) | true, false => ((told r x).1, !(told r x).2)
      | false, true => (!(told r x).1, (told r x).2) | true, true => told r x) + phase r] (false, false) = slid (p, q) r x := by decide

theorem act_page (o : Op n) (c : System n) : page (o.act c) = cross (everyExchange (n + 1)) (line o) (page c) := by
  cases o with
  | step a =>
    have st : Stopped (everyExchange (n + 1)) c.records (line (.step a)) ↔ ((a, false) ∈ c.records ∨ (a, true) ∈ c.records) := by
      show (∃ o ∈ c.records, (0 : Fin (n + 1)) = a.succ ∨ o.1.succ = a.succ) ↔ _
      constructor
      · rintro ⟨⟨b, q⟩, ho, h | h⟩
        · exact absurd h.symm (Fin.succ_ne_zero a)
        · obtain rfl := Fin.succ_injective _ h; cases q
          · exact Or.inl ho
          · exact Or.inr ho
      · rintro (h | h)
        · exact ⟨_, h, Or.inr rfl⟩
        · exact ⟨_, h, Or.inr rfl⟩
    unfold cross
    by_cases s : (a, false) ∈ c.records ∨ (a, true) ∈ c.records
    · rw [if_pos (show Stopped _ (page c).book _ from st.2 s)]
      refine Page.ext (funext fun b => ?_) rfl
      show Function.update c.strip a.succ _ b = if b = a.succ then Fin.cases (motive := fun _ => Minimal.Place) (c.strip 0) (fun b => slid (recs c.records b) (c.strip 0) (c.strip b.succ)) b else c.strip b
      by_cases h : b = a.succ
      · subst h
        rw [Function.update_self, if_pos rfl]
        show _ = slid (recs c.records a) (c.strip 0) (c.strip a.succ)
        have k := held_place (decide ((a, false) ∈ c.records)) (decide ((a, true) ∈ c.records)) (c.strip 0) (c.strip a.succ) (by simpa using s)
        rw [show recs c.records a = (decide ((a, false) ∈ c.records), decide ((a, true) ∈ c.records)) from rfl, ← k, ← rel_is]
        rfl
      · rw [Function.update_of_ne h, if_neg h]
    · rw [if_neg (show ¬ Stopped _ (page c).book _ from fun h => s (st.1 h))]
      refine Page.ext (funext fun b => ?_) rfl
      show Function.update c.strip a.succ _ b = if b = a.succ then Simple.turn (c.strip b) else c.strip b
      push Not at s
      by_cases h : b = a.succ
      · subst h
        rw [Function.update_self, if_pos rfl]
        have k := next_place (c.strip 0) (c.strip a.succ)
        rw [← rel_is] at k
        simp only [s.1, s.2, decide_false]; exact k
      · rw [Function.update_of_ne h, if_neg h]
  | stepReference =>
    have st : Stopped (everyExchange (n + 1)) c.records (line .stepReference) ↔ c.Fixed 0 := by
      show (∃ o ∈ c.records, (0 : Fin (n + 1)) = 0 ∨ o.1.succ = 0) ↔ ∃ o ∈ c.records, (0 : Fin (n + 1)) = 0 ∨ (0 : Fin (n + 1)) = o.1.succ
      simp
    rw [show Op.act .stepReference c = if c.Fixed 0 then c else { c with strip := Function.update c.strip 0 (next (c.strip 0)) } from rfl]
    unfold cross
    by_cases s : c.Fixed 0
    · rw [if_pos (show Stopped _ (page c).book _ from st.2 s), if_pos s]
      refine Page.ext (funext fun b => ?_) rfl
      show c.strip b = if b = 0 then Fin.cases (motive := fun _ => Minimal.Place) (c.strip 0) (fun b => slid (recs c.records b) (c.strip 0) (c.strip b.succ)) b else c.strip b
      by_cases h : b = 0
      · subst h; rfl
      · rw [if_neg h]
    · rw [if_neg (show ¬ Stopped _ (page c).book _ from fun h => s (st.1 h)), if_neg s]
      refine Page.ext (funext fun b => ?_) rfl
      show Function.update c.strip 0 _ b = if b = 0 then Simple.turn (c.strip b) else c.strip b
      by_cases h : b = 0
      · subst h; rw [Function.update_self, if_pos rfl]; rfl
      · rw [Function.update_of_ne h, if_neg h]
  | swap a b =>
    have ex : everyExchange (n + 1) (finProdFinEquiv (a, b)) = Equiv.swap a b := by simp [everyExchange]
    rw [show Op.act (.swap a b) c = if c.Fixed a ∨ c.Fixed b then c else { c with strip := c.strip ∘ Equiv.swap a b } from rfl]
    unfold cross
    have mv : ∀ x, Moves (everyExchange (n + 1)) (.inr (finProdFinEquiv (a, b))) x ↔ a ≠ b ∧ (x = a ∨ x = b) := fun x => by
      show everyExchange (n + 1) (finProdFinEquiv (a, b)) x ≠ x ↔ _
      rw [ex, Equiv.swap_apply_ne_self_iff]
    have pl : ∀ d : System n, page { d with strip := d.strip ∘ Equiv.swap a b } = { page d with ring := Simple.step (everyExchange (n + 1)) (.inr (finProdFinEquiv (a, b))) (page d).ring } := fun d =>
      Page.ext (funext fun x => by show d.strip (Equiv.swap a b x) = d.strip (everyExchange (n + 1) (finProdFinEquiv (a, b)) x); rw [ex]) rfl
    by_cases ab : a = b
    · subst ab
      rw [if_neg (show ¬ Stopped _ (page c).book (line (.swap a a)) from by
        rintro ⟨o, -, h | h⟩ <;> exact ((mv _).1 h).1 rfl)]
      have idl : { c with strip := c.strip ∘ Equiv.swap a a } = c := by cases c; simp
      have := pl c; rw [idl] at this
      split_ifs <;> [exact this; (rw [idl]; exact this)]
    · have st : Stopped (everyExchange (n + 1)) c.records (line (.swap a b)) ↔ c.Fixed a ∨ c.Fixed b := by
        show (∃ o ∈ c.records, Moves _ _ 0 ∨ Moves _ _ o.1.succ) ↔ (∃ o ∈ c.records, a = 0 ∨ a = o.1.succ) ∨ ∃ o ∈ c.records, b = 0 ∨ b = o.1.succ
        simp only [mv]
        constructor
        · rintro ⟨o, ho, ⟨-, h | h⟩ | ⟨-, h | h⟩⟩
          · exact Or.inl ⟨o, ho, Or.inl h.symm⟩
          · exact Or.inr ⟨o, ho, Or.inl h.symm⟩
          · exact Or.inl ⟨o, ho, Or.inr h.symm⟩
          · exact Or.inr ⟨o, ho, Or.inr h.symm⟩
        · rintro (⟨o, ho, h | h⟩ | ⟨o, ho, h | h⟩)
          · exact ⟨o, ho, Or.inl ⟨ab, Or.inl h.symm⟩⟩
          · exact ⟨o, ho, Or.inr ⟨ab, Or.inl h.symm⟩⟩
          · exact ⟨o, ho, Or.inl ⟨ab, Or.inr h.symm⟩⟩
          · exact ⟨o, ho, Or.inr ⟨ab, Or.inr h.symm⟩⟩
      by_cases s : c.Fixed a ∨ c.Fixed b
      · rw [if_pos (show Stopped _ (page c).book _ from st.2 s), if_pos s]; rfl
      · rw [if_neg (show ¬ Stopped _ (page c).book _ from fun h => s (st.1 h)), if_neg s]; exact pl c
  | query a q =>
    unfold cross
    rw [if_neg (show ¬ Stopped _ (page c).book (line (.query a q)) from fun h => h)]
    have sh : (page c).shows (a, q) = (if q then (c.rel a).2 else (c.rel a).1) := by
      rw [rel_is]; rfl
    show page (if (if q then (c.rel a).2 else (c.rel a).1) = true then _ else _) = if (page c).shows (a, q) = true then _ else _
    rw [sh]; split_ifs <;> rfl

theorem run_page (w : List (Op n)) (c : System n) : page (c.run w) = Minimal.run (everyExchange (n + 1)) (w.map line) (page c) := by
  induction w generalizing c with
  | nil => rfl
  | cons o w ih => show page ((o.act c).run w) = Minimal.run _ (w.map line) (cross _ (line o) (page c)); rw [ih, act_page]

theorem run_of (v : List (Line n ((n + 1) * (n + 1)))) (c : System n) : page (c.run (v.map ofLine)) = Minimal.run (everyExchange (n + 1)) v (page c) := by
  rw [run_page, List.map_map, show line ∘ ofLine = (id : Line n _ → _) from funext line_of, List.map_id]

/-! ## One sequence undoes everything that was done without a record -/

/-- the new state of a strip that is stepped, by what is recorded of it -/
def stepped (p q : Bool) (r x : State) : State :=
  next^[phase (match p, q with
      | false, false => next (next^[phase x + 3 * phase r] (false, false))
      | true, false => ((next^[phase x + 3 * phase r] (false, false)).1, !(next^[phase x + 3 * phase r] (false, false)).2)
      | false, true => (!(next^[phase x + 3 * phase r] (false, false)).1, (next^[phase x + 3 * phase r] (false, false)).2)
      | true, true => next^[phase x + 3 * phase r] (false, false)) + phase r] (false, false)
theorem stepped_four : ∀ (p q : Bool) (r x : State), stepped p q r (stepped p q r (stepped p q r (stepped p q r x))) = x := by decide

/-- an operation that queries nothing -/
def free : Op n → Bool
  | .query _ _ => false
  | _ => true

theorem free_records (o : Op n) (h : free o = true) (c : System n) : (o.act c).records = c.records := by
  cases o with
  | step a => rfl
  | stepReference => show (if _ then _ else _ : System n).records = _; split_ifs <;> rfl
  | swap a b => show (if _ then _ else _ : System n).records = _; split_ifs <;> rfl
  | query a q => cases h

theorem four_times (o : Op n) (h : free o = true) (c : System n) : o.act (o.act (o.act (o.act c))) = c := by
  cases o with
  | step a =>
    have e : ∀ d : System n, (Op.step a).act d = (⟨Function.update d.strip a.succ (stepped (decide ((a, false) ∈ d.records)) (decide ((a, true) ∈ d.records)) (d.strip 0) (d.strip a.succ)), d.records⟩ : System n) := fun d => rfl
    simp only [e, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero a).symm, Function.update_idem, stepped_four, Function.update_eq_self]
  | stepReference =>
    have e : ∀ d : System n, Op.stepReference.act d = if d.Fixed 0 then d else { d with strip := Function.update d.strip 0 (next (d.strip 0)) } := fun d => rfl
    have f : ∀ (s : Fin (n + 1) → State), (System.mk s c.records).Fixed 0 ↔ c.Fixed 0 := fun _ => Iff.rfl
    have t : ∀ s : State, next (next (next (next s))) = s := by decide
    by_cases k : c.Fixed 0
    · simp only [e, if_pos k]
    · simp only [e, if_neg k, f, Function.update_self, Function.update_idem, t, Function.update_eq_self]
  | swap a b =>
    have e : ∀ d : System n, (Op.swap a b).act d = if d.Fixed a ∨ d.Fixed b then d else { d with strip := d.strip ∘ Equiv.swap a b } := fun d => rfl
    have f : ∀ (s : Fin (n + 1) → State) x, (System.mk s c.records).Fixed x ↔ c.Fixed x := fun _ _ => Iff.rfl
    by_cases k : c.Fixed a ∨ c.Fixed b
    · simp only [e, if_pos k]
    · simp only [e, if_neg k, f]
      have s : ∀ s : Fin (n + 1) → State, (s ∘ Equiv.swap a b) ∘ Equiv.swap a b = s := fun s => by funext x; simp
      simp only [s]
  | query a q => cases h

/-- the way back -/
def back (w : List (Op n)) : List (Op n) := ((w.filter free).reverse).flatMap fun o => [o, o, o]

theorem run_app (u v : List (Op n)) (c : System n) : c.run (u ++ v) = (c.run u).run v := List.foldl_append

theorem free_run (w : List (Op n)) (h : ∀ o ∈ w, free o = true) (c : System n) : (c.run w).records = c.records := by
  induction w generalizing c with
  | nil => rfl
  | cons o w ih => exact (ih (fun o ho => h o (List.mem_cons_of_mem _ ho)) _).trans (free_records o (h o List.mem_cons_self) c)

theorem back_free (w : List (Op n)) : ∀ o ∈ back w, free o = true := by
  intro o ho
  simp only [back, List.mem_flatMap, List.mem_reverse, List.mem_filter] at ho
  obtain ⟨p, ⟨-, hp⟩, h⟩ := ho
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h
  rw [h]; exact hp

theorem grows (o : Op n) (c : System n) : c.records ⊆ (o.act c).records := by
  by_cases h : free o = true
  · rw [free_records o h]
  · cases o with
    | query a q =>
      show _ ⊆ (if (if q then (c.rel a).2 else (c.rel a).1) = true then { c with records := insert (a, q) c.records } else c : System n).records
      by_cases b : (if q then (c.rel a).2 else (c.rel a).1) = true
      · rw [if_pos b]; exact Finset.subset_insert _ _
      · rw [if_neg b]
    | _ => exact absurd rfl h
theorem run_grows (w : List (Op n)) (c : System n) : c.records ⊆ (c.run w).records := by
  induction w generalizing c with
  | nil => exact subset_rfl
  | cons o w ih => exact (grows o c).trans (ih _)

theorem goes_back (w : List (Op n)) (c : System n) (h : (c.run w).records = c.records) : (c.run w).run (back w) = c := by
  induction w generalizing c with
  | nil => rfl
  | cons o w ih =>
    have h1 : (o.act c).records = c.records := subset_antisymm ((run_grows w _).trans h.subset) (grows o c)
    have h2 := ih (o.act c) (h.trans h1.symm)
    show ((o.act c).run w).run (back (o :: w)) = c
    by_cases f : free o = true
    · have e : back (o :: w) = back w ++ [o, o, o] := by simp [back, f]
      rw [e, run_app, h2]; exact four_times o f c
    · have e : back (o :: w) = back w := by simp [back, f]
      rw [e, h2]
      cases o with
      | query a q =>
        have k : (Op.query a q).act c = if (if q then (c.rel a).2 else (c.rel a).1) then { c with records := insert (a, q) c.records } else c := rfl
        by_cases b : (if q then (c.rel a).2 else (c.rel a).1) = true
        · rw [k, if_pos b] at h1 ⊢; exact congrArg (System.mk c.strip) h1
        · rw [k, if_neg b]
      | _ => exact absurd rfl f

theorem claim2 : Claim2_records := by
  intro n
  obtain ⟨-, b⟩ := @Paper.theorem8 n _ (everyExchange (n + 1))
  refine ⟨fun w => ⟨back w, fun c => ⟨free_run _ (back_free w) c, goes_back w c⟩⟩, fun w w' c h e => ?_, fun c k h => ?_⟩
  · exact h (subset_antisymm (by have := run_grows w' (c.run w); rwa [e] at this) (run_grows w c))
  · refine b (fun i => page (c i)) k fun i hi => ?_
    obtain ⟨w, h, ne⟩ := h i hi
    exact ⟨w.map line, by rw [← run_page, ← h], ne⟩

end Paper50.Bridge
