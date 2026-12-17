/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_filtering_by_the_next_state_never_drops_the_actual_wiring
title: Each full update has a branch retaining the real wiring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The installed mask interpretation of the NOR cross in row 1535, and the step of row 1527.
statement: Every true list of masks in the candidate lists survives in the branch indexed by its actual next state. This holds even when many marks change at once.
-/
import Definitions.Def_APFSeeker_ThePossibleWiringsAtEachStepOfAFourKnockRun
import Theorems.Thm_APFSib_if_the_E4_search_passes_every_eight_mark_network_of_crosses_over_at_most_two_things_that_meets_all_is_E4_renamed

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

theorem part (x m : ℕ) (ms : List ℕ) (hm : m ∈ ms) :
    ∃ ys, (((x &&& m) == 0),ys) ∈ parts x ms ∧ m ∈ ys := by
  let b := (x &&& m) == 0
  let ys := ms.filter fun k => ((x &&& k) == 0) == b
  have mem : m ∈ ys := List.mem_filter.mpr ⟨hm,by simp [b]⟩
  have ne : ys.isEmpty = false := by
    rcases h : ys with _ | ⟨a,l⟩
    · rw [h] at mem
      contradiction
    · rfl
  refine ⟨ys, List.mem_filterMap.mpr ⟨b,by cases b <;> simp,?_⟩,mem⟩
  change (if ys.isEmpty then none else some (b,ys)) = some (b,ys)
  rw [ne]; rfl

theorem survives (x : ℕ) (Os : List (List ℕ)) (W : List ℕ)
    (hw : W ∈ leafOk.choices' Os) :
    ∃ Os', (response x W,Os') ∈ branches x Os ∧ W ∈ leafOk.choices' Os' := by
  induction Os generalizing W with
  | nil =>
    simp only [leafOk.choices',List.mem_singleton] at hw
    subst W
    exact ⟨[],by simp [branches,response],by simp [leafOk.choices']⟩
  | cons ms Os ih =>
    rw [leafOk.choices',List.mem_flatMap] at hw
    obtain ⟨T,ht,u⟩ := hw
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp u
    obtain ⟨ys,hys,hym⟩ := part x m ms hm
    obtain ⟨Os',ha,hb⟩ := ih T ht
    refine ⟨ys :: Os',?_,?_⟩
    · rw [branches]
      exact List.mem_flatMap.mpr ⟨_,hys,List.mem_map.mpr ⟨_,ha,rfl⟩⟩
    · rw [leafOk.choices',List.mem_flatMap]
      exact ⟨T,hb,List.mem_map.mpr ⟨m,hym,rfl⟩⟩

theorem responseCode (x : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    response x (List.ofFn f) = code (fun i => (x &&& f i) == 0) := by
  induction n with
  | zero => simp [code,response]
  | succ n ih =>
    rw [List.ofFn_succ,response,code,ih]

theorem nextCode {n : ℕ} (w : Net n) (z : Fin n → Bool) (a : Bool) :
    response (Nat.bit a (code z)) (List.ofFn fun i => maskOf (w i)) = code (step w a z) := by
  rw [responseCode]
  congr 1
  funext i
  exact (cross_eq_mask w a z none i).symm

end Seeker.Force184
