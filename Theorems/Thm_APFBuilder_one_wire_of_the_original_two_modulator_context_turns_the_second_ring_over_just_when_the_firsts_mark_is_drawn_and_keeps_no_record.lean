/-
name: APFBuilder_one_wire_of_the_original_two_modulator_context_turns_the_second_ring_over_just_when_the_firsts_mark_is_drawn_and_keeps_no_record
title: One wire of the original two-modulator context turns the second ring over just when the first's mark is drawn, and keeps no record
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the builder, Closet builder/602, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. The wire leaves the first ring, and every place's own cell, as they were.
 2. A held second ring is turned over, the knock done twice, exactly when the first's cell 3 is marked.
 3. It runs from every room of the original world, and its kept set is empty.
 4. Done at each of the first's four moments, with the first taking its own step between, it leaves the second where it was.
note: An act that is available. Nothing on file makes it happen for two occupants at one place. It turns over the second itself and not a copy, and holds no sum of the four crossings. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFBuilder_TheWireByWhichTheFirstsMarkTurnsTheSecondRingOverAndOneMomentOfTheTwo

set_option autoImplicit false

namespace Builder.TurnsOver602

open LawsOfForm APFPaper1.Continuation APFOne

open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf drawCell cellReads)

open APFOne.OccupiedFlight (charge)

open Seeker.Dispatch (Room keys)

open Seeker.Contact (Memory)

open Seeker.Fiber220 (toggle)

open APFPaper5.K1.SideAndRing (held knock)

/-- **1. The first is left as it was,** and so is every place's own cell. -/
theorem the_first_is_as_it_was (m : Memory) : firstOf (turnedOver m) = firstOf m ∧ (turnedOver m).1 = m.1 := by
  constructor
  · apply Prod.ext
    · rfl
    · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl

theorem on_the_second (m : Memory) : readsCell (secondOf (turnedOver m)) =
    ((readsCell (secondOf m)).1, flips ((readsCell (firstOf m)).2 3) (readsCell (secondOf m)).1 (readsCell (secondOf m)).2) := by
  have t : ∀ c b : Expr, ∀ ρ, eval ρ (toggle c b) = xor (eval ρ c) (eval ρ b) := by
    intro c b ρ
    change (!((!(eval ρ c || eval ρ b)) || !((!(eval ρ c)) || !(eval ρ b)))) = _
    cases eval ρ c <;> cases eval ρ b <;> rfl
  have b : ∀ x y : Expr, ∀ ρ, eval ρ (both x y) = (eval ρ x && eval ρ y) := by
    intro x y ρ
    change (!((!(eval ρ x)) || !(eval ρ y))) = _
    cases eval ρ x <;> cases eval ρ y <;> rfl
  apply Prod.ext
  · rfl
  · funext k
    have e : (readsCell (secondOf (turnedOver m))).2 k =
        eval (cellReads twoModulators.dims m) (toggle (when k.val) (.var (12 + k.val))) := by
      rw [← APFMark.Inside.what_is_drawn_on_a_state_reads_as_the_archives_evaluation]
      fin_cases k <;> rfl
    rw [e, t]
    fin_cases k <;>
      first
        | rfl
        | (change xor (eval _ (both firstsMark (.cross secondsDrive))) _ = _; rw [b]; rfl)
        | (change xor (eval _ (both firstsMark secondsDrive)) _ = _; rw [b]; rfl)

theorem on_a_held_ring : ∀ (p d : Bool) (r : Fin 8 → Bool), held (d, r) →
    (d, flips p d r) = if p then knock (knock (d, r)) else (d, r) := by decide +kernel

/-- **2. The second, held, is turned over just when the first's mark is drawn.** Turned over is the knock done twice. -/
theorem the_second_is_turned_over_just_when_the_firsts_mark_is_drawn (m : Memory) (h : held (readsCell (secondOf m))) :
    readsCell (secondOf (turnedOver m)) =
      if (readsCell (firstOf m)).2 3 then knock (knock (readsCell (secondOf m))) else readsCell (secondOf m) := by
  rw [on_the_second]; exact on_a_held_ring _ _ _ h

/-- **3. It runs from every room, and keeps no record.** -/
theorem it_runs_and_keeps_no_record (s : Room) : Executes step word s (s.1, turnedOver s.2) ∧ charge word = ∅ := by
  refine ⟨⟨_, ⟨trivial, rfl⟩, rfl⟩, ?_⟩
  classical
  have sides : ∀ (m : Memory) (i : Fin 2), sideAt twoModulators.dims twoModulators.content i (turnedOver m) =
      sideAt twoModulators.dims twoModulators.content i m := by intro m i; fin_cases i <;> rfl
  change (APFMark.Words.keptFrag twoModulators twoModulators twoModulators (.wire twoModulators over)).map (inrE gTwo) ∪ ∅ = ∅
  rw [Finset.union_empty]
  have e : APFMark.Words.keptFrag twoModulators twoModulators twoModulators (.wire twoModulators over) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    rw [APFMark.Words.keptFrag] at hi
    obtain ⟨_, _, hi', z, ne⟩ := Finset.mem_filter.mp hi
    exact ne (sides z ⟨i.val, hi'⟩)
  rw [e, Finset.map_empty]

/-- **4. Over the first's whole round the second is turned over twice, and is where it was.** So the act leaves the second as it
was, round by round, and by itself holds no sum of the four crossings. -/
theorem over_a_round_the_second_is_where_it_was : ∀ a, held a → ∀ b, held b → moment^[4] (a, b) = (a, b) := by decide +kernel

end Builder.TurnsOver602
