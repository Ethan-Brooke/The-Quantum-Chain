/-
APF Foundation Ledger — private research, Seeker 236
name: APFSeeker_a_common_test_seeing_one_half_turn_forces_a_change_by_a_cycle_of_three_pairs
title: One question seeing a half turn rules out simultaneous invisibility by three pair substitutions
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Papers 1 and 5 Supplements, records 154, 200 and 221, K4 row 2272, Seeker 235.
statement: One question seeing a half turn rules out simultaneous invisibility by three pair substitutions.
note: Supplied original B06. No new premise or physical pairing adopted.
-/
import Definitions.Def_APFSeeker_OneContinuationForEachRemainingSignAfterAnyFirstPair

set_option autoImplicit false

namespace Seeker.Factor236

open LawsOfForm APFPaper1.Continuation APFOne
open APFMark.Inside (Wire twoModulators runWire sideAt readsCell firstOf secondOf thenWire)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Domain089 (context89 afterService89 serveThenSettle89)
open Seeker.Dispatch (Room keys)
open Seeker.Contact (Memory)
open APFPaper5.K1.SideAndRing (held)
open APFOne.TurnWriter
open APFOne.FirstPairRecord (start)
open APFOne.TicksBeforePair (site)
open Seeker.Derivation (sameWord flatCut flatWrite flatFinish)
open Seeker.Pair083 (named83)
open Seeker.Return (cls satisfies)
open Seeker.Knock132 Seeker.Self232 Seeker.Keep233
open Seeker.Hand234
open Seeker.Join235

/-- Turn the first two together, then the outer two, then undo the
last two together. Only the first sign has moved, by half a turn. -/
theorem around {A : Type} {F : Signs → Signs → A} {T : Question}
    (g : ∀ a b, F (spin a) (spin b) = F a b) (k : triangle F T)
    (a b c : Signs) : T (spin (spin a)) b c = T a b c :=
  (k.2.2 _ _ _ _ (spin (spin a)) (g b c)).symm.trans
    ((k.2.1 _ _ _ _ (spin b) (g (spin a) c)).trans (k.1 _ _ _ _ c (g a b)))

theorem forcesChange {A : Type} {F : Signs → Signs → A} {T : Question}
    (k : triangle F T) (h : sensitive T) : diagonal F := by
  by_contra n
  obtain ⟨a,b,c,seen⟩ := h
  exact seen (around (fun i j => of_not_not (fun d => n ⟨i,j,d⟩)) k a b c)

/-- Sensitivity is asked only on the three-way question, not on F. -/
theorem forcesReuse {A : Type} {F : Signs → Signs → A} {T : Question}
    (h : stable F) (l : lost F) (k : triangle F T) (z : sensitive T) :
    exactFor F false ∧ (∃ e : A → Signs, regroup F e) ∧
      ∀ a b, F (spin a) (spin b) ≠ F a b := by
  have d := forcesChange k z
  have u := (togetherForces h l d).2
  exact ⟨(classify h l).1 d,(equivalence h l u).mp d,everyPair h l d⟩

theorem shiftLast {T : Question} (t : triangle (result true) T) (a b c : Signs) :
    T a b (spin (spin c)) = T a b c := by
  have k := t.2.1
  have f : T (spin (spin a)) b (spin (spin c)) = T a b c :=
    (k _ _ _ _ b (differenceStays (spin a) (spin c))).trans
      (k _ _ _ _ b (differenceStays a c))
  exact (around differenceStays t a b (spin (spin c))).symm.trans f

end Seeker.Factor236
