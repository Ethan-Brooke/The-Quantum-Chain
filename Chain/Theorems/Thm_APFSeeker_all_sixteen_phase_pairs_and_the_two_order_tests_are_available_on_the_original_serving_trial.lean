/-
APF Foundation Ledger — private research, Seeker 291
name: APFSeeker_all_sixteen_phase_pairs_and_the_two_order_tests_are_available_on_the_original_serving_trial
title: All sixteen phase pairs and the two order tests are available on the original serving trial
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 5 Supplement v7.33, Seeker 277 and 278, rows 2272 and 2277, records 218, 221 and 230 at e6e14ea4.
statement: All sixteen phase pairs and the two order tests are available on the original serving trial. Separate worlds. Every transfer and reference used as a mathematical comparison is explicit.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Theorems.Thm_APFSeeker_even_together_the_balanced_joint_and_the_matrix_miss_the_absolute_sign_on_the_original_trial

set_option autoImplicit false

namespace Seeker.Destination291

open LawsOfForm APFOne APFPaper1.Continuation APFOne.OccupiedFlight
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (LocalWord home launch Complete)
open Seeker.Frame194 Seeker.Axes277
open Seeker.Way278 (Distinction)
open APFPaper6.TurnRule3 (V3 Num4)
open APFTwoG (NumG)
open APFTwoG.TwoWays (Joint2 pairOf quarter jquarter)
open APFTwoG.MarkWorld (Rc relay SideOpen)
open APFTwoG.Place (cpart)
open APFSib.TwentyNovember (countAt ticks)

variable {C : NNReal} {hr : Respects C} {b : Bool} {u v : LocalWord} {x y : Room}
open Seeker.Time185 Seeker.Orbit101

theorem starts (h : served C hr b u x (0,0)) (i j : Fin 4) :
    ∃ (p : LocalWord) (z : Room), served C hr b (u.append p) z (i,j) ∧ z.1 = x.1 := by
  have left : ∃ (p : LocalWord) (z : Room), served C hr b (u.append p) z (i,0) ∧ z.1 = x.1 := by
    fin_cases i
    · exact ⟨.nil _,x,by rw [Word.append_nil]; exact h,rfl⟩
    · exact ⟨_,_,firstPaid h,rfl⟩
    · have f := firstPaid (firstPaid h)
      rw [Word.append_assoc] at f
      exact ⟨_,_,f,rfl⟩
    · have f := firstPaid (firstPaid (firstPaid h))
      rw [Word.append_assoc,Word.append_assoc] at f
      exact ⟨_,_,f,rfl⟩
  obtain ⟨p,z,k,e⟩ := left
  fin_cases j
  · exact ⟨p,z,k,e⟩
  · have f := secondPaid k
    rw [Word.append_assoc] at f
    exact ⟨_,_,f,e⟩
  · have f := secondPaid (secondPaid k)
    rw [Word.append_assoc,Word.append_assoc] at f
    exact ⟨_,_,f,e⟩
  · have f := secondPaid (secondPaid (secondPaid k))
    rw [Word.append_assoc,Word.append_assoc,Word.append_assoc] at f
    exact ⟨_,_,f,e⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) :
    HeldGrid138.OriginalRun C hr b 0 ∧
    ∃ (d : LocalWord) (s : Room),
      let w := (startLeg 0 0).append d
      served C hr b w s (0,0) ∧ s.1 = home.1 ∧
      ∀ n : ℕ,
        let l := room101 n (mirror (jRoom s))
        let r := room101 n (jRoom (mirror s))
        let u := ((jPath w).append mirrorWord).append (laps101 n)
        let v := (jPath (w.append mirrorWord)).append (laps101 n)
        Distinction C hr b u v l r ∧
        (∀ (rec : Rc → Bool) (k : Fin 3),
          (accepts rec k true (asOne l) ↔ allowed C b u) ∧
          (accepts rec k true (asOne r) ↔ allowed C b v)) ∧
        (∀ i j : Fin 4, ∃ (p : LocalWord) (z : Room),
          served C hr b ((w.append p).append (laps101 n)) z (i,j) ∧ z.1 = l.1) := by
  obtain ⟨first,d,s,h,e,g⟩ := Way278.named C hc hr b
  refine ⟨first,d,s,h,e,fun n => ⟨(g n).1,calibrated (g n).1,fun i j => ?_⟩⟩
  obtain ⟨p,z,k,f⟩ := starts h i j
  exact ⟨p,_,Way278.flyPaid k n,Way278.flightEq z (mirror (jRoom s)) f n⟩

end Seeker.Destination291
