/-
name: APFVoid_A_trial_sees_only_its_two_neighbours_and_cannot_be_made_twice_at_once_at_one_edge_and_no_reader_of_the_inner_marks_alone_serves_families_of_every_size
title: A trial sees only its two neighbours and cannot be made twice at once at one edge, and no reader of the inner marks alone serves families of every size
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void 040, each member meets each partner once on 096 (Closet void/encounters-096), 23 December 2026, 15:00. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 neighbours, forcedWait, grows, finiteLimit, fixedMarks: how far this room goes.
note: P10 is not claimed derived and stays counted, once. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Theorems.Thm_APFVoid_With_the_members_brought_up_once_and_no_list_kept_outside_the_run_meets_each_pair_once_and_ends_in_the_same_room_at_the_same_three_units_as_before
import Definitions.Def_APFVoid_OneLoadingPassAndThenTheTrials

set_option autoImplicit false

noncomputable section

namespace Astra.Scope096

open APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room)

open JointReading096 (Family J score)

open Line096 LineWire096

open NativeGuard096 (data Data)

open Crossings096

open TwoInputs096 (Phase)

/-- The current test, including its sign, factors through the two adjacent
    cards alone. The other two cards can differ arbitrarily. -/
theorem neighbours (s z : Room) (u : Try)
    (a : left (tab s) u.1=left (tab z) u.1) (b : mate (tab s) u.1=mate (tab z) u.1) :
    (∃ r, Executes step (check u) s r) ↔ (∃ r, Executes step (check u) z r) := by
  simp only [LineWire096.next,permits,enabled,pair,a,b]
  simp

theorem forcedWait (s r : Room) (i : Edge) (b : Option Bool)
    (h : Executes step (check (i,b)) s r) :
    b=arm (obs (pair (tab s) i)) ∧ enabled (tab r) i=false := by
  obtain ⟨v,rfl⟩ := (LineWire096.next _ _ _).mp h
  simp only [permits,Bool.and_eq_true,beq_iff_eq] at v
  refine ⟨v.2.symm,?_⟩
  rw [(moves _ _).1]
  have rel (t : Line) (j : Edge) : enabled t j=true → enabled (swap t j) j=false := by
    cases j <;> simp [enabled,left,mate,swap] <;> intro a b <;> simp [b]
  exact rel _ _ v.1

/-- The unbounded reading for repeated live members is fixed by the original
    two-family test. This uses no requirement of recovery on arbitrary lists. -/
theorem grows (C : NNReal) (ok : 4≤cap C gTwo) (n : ℕ) :
    J C n 1 (List.replicate n 0) [0]=(n:ℤ) := by
  rw [JointReading096.pairs C ok]
  have e : TwoInputs096.answer (0,0)=1 := TwoInputs096.calibration.1
  simp [score,e]

theorem finiteLimit {S : Type} [Finite S] (put : ℕ → S) (decode : S → ℤ)
    (C : NNReal) (ok : 4≤cap C gTwo) :
    ¬∀ n : ℕ, decode (put n)=J C n 1 (List.replicate n 0) [0] := by
  intro h
  have inject : Function.Injective put := by
    intro i j e
    have z := congrArg decode e
    rw [h,h,grows C ok,grows C ok] at z
    exact_mod_cast z
  exact @not_finite ℕ inferInstance (Finite.of_injective put inject)

/-- Scope is a reader driven only by these interior Boolean values.
    A changing spatial field or a continuing source is outside this bound. -/
theorem fixedMarks (rooms : ℕ → Room) (decode : Data → ℤ) (C : NNReal) (ok : 4≤cap C gTwo) :
    ¬∀ n : ℕ, decode (data (rooms n))=J C n 1 (List.replicate n 0) [0] :=
  finiteLimit (fun n => data (rooms n)) decode C ok

end Astra.Scope096
