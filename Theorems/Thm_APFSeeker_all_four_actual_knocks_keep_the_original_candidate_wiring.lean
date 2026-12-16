/-
APF Foundation Ledger — private research, Seeker 184
name: APFSeeker_all_four_actual_knocks_keep_the_original_candidate_wiring
title: All four held-to-held runs retain the original mask list
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The four first-arrival bounds of row 1562 applied to the new branching law.
statement: Each network of eight marks satisfying the actual held and transition clauses survives the complete four-run check when the initial lists contain its wiring.
-/
import Theorems.Thm_APFSeeker_every_actual_knock_goes_to_the_next_stage_of_the_wiring_check

set_option autoImplicit false

namespace Seeker.Force184
open APFSib.EightMarks

theorem four (w : Net 8) (h : Fin 4 → Fin 8 → Bool) (hA : Halves w h)
    (L : List ℕ) (hs : ℕ → ℕ) (g : ∀ c : Fin 4, hs c.val = code (h c))
    (g1 : ∀ c : Fin 4, hs (c.val+1) = code (h (c+1))) (Os : List (List ℕ))
    (mem : (List.ofFn fun i => maskOf (w i)) ∈ leafOk.choices' Os)
    (passed : walk L hs (4 * 2 ^ 8 + 4) 0 (hs 0) [hs 0] Os = true) :
    allowed L (List.ofFn fun i => maskOf (w i)) = true := by
  obtain ⟨t3,b3,k3⟩ := stage w h hA L hs g g1 3 0
    (fun _ _ _ hw last => List.all_eq_true.mp last _ hw)
  obtain ⟨t2,b2,k2⟩ := stage w h hA L hs g g1 2 (t3+1)
    (fun f hf _ hw last => k3 f (by omega) _ hw last)
  obtain ⟨t1,b1,k1⟩ := stage w h hA L hs g g1 1 (t2+t3+2)
    (fun f hf _ hw last => k2 f (by omega) _ hw last)
  obtain ⟨t0,b0,k0⟩ := stage w h hA L hs g g1 0 (t1+t2+t3+3)
    (fun f hf _ hw last => k1 f (by omega) _ hw last)
  exact k0 (4 * 2 ^ 8 + 4) (by omega) Os mem passed

end Seeker.Force184
