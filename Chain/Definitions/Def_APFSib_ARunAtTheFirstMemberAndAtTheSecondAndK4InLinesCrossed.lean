/-
name: APFSib_ARunAtTheFirstMemberAndAtTheSecondAndK4InLinesCrossed
title: A run at the first member and at the second and K4 in lines crossed
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Sib, 24 December 2026, handed over by Sib 696 and 697 after Auditor 325 to 328A, on record 283. Proofs unchanged, placed by the builder with definitions apart from theorems. No landed file is changed.
status: definitions only.
statement: in words.
 Defined here: Pair, AtFirst, AtSecond, Pairs, K4. As the source has them.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFSib_ATurnOfMergedRunsAndRunsThatTurnOneRingOrKeepOne
import Definitions.Def_APFSib_TheWayBackOfMergedRunsALoopAndK3InLinesCrossed
import Theorems.Thm_APFSib_Runs_merged_that_are_done_and_then_taken_back_leave_so_many_times_nothing_and_some_leave_most_rings_as_they_were_and_turn_the_others
import Theorems.Thm_APFSib_K3_holds_in_lines_crossed_with_the_way_back_the_group_of_turns_the_common_knock_as_the_rate_one_ring_turned_alone_and_what_turns_settle_to

set_option autoImplicit false

namespace APFSib.Lines

open APFPaper1.Continuation APFPaper1.Source APFB06 APFPaper5.K1 APFB06.ByTheTie APFPaper1.RecordOccupant

open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach APFSib.K1OnRecords APFSib.K1OnNRings APFSib.K2Readout

open APFOccupant.RingWords APFOccupant.RingWordsSpread APFB06.SentenceBySentence APFSib.K1Finish APFBuilder.K1Closed

open APFSib.HeldRingWorld hiding D

open APFBuilder.OccupantRebuilt APFSib.K1Experiments APFSib.K1FromTheTable Matrix APFSib.K2OnTallies

open APFSib.K2OnTheOccupant hiding StrongEq nullCont runScore runScore_eq the_closed_readout_quotient strongly_equivalent_exactly_when_scored_alike

open APFSib.K2FixedClose hiding paidAt paidAt_eq shareAt

open APFSib.K4OnTheOccupant APFSib.DrawnOccupant

variable {m n : ℕ} {eps : ℝ}

/-- `z` reads the pair of what `x` and `y` read -/
def Pair (x : Settled' m) (y : Settled' n) (z : Settled' (m * n)) : Prop := data z = across (data x) (data y)

/-- a run on the context that does to the first member what `u` does, and nothing to the second; and one for the second -/
def AtFirst (u : DataRun m) (Uo : DataRun (m * n)) : Prop :=
  ∀ (x : Settled' m) (y : Settled' n) (z : Settled' (m * n)), Pair x y z → data (crossed Uo.lines z) = across (data (crossed u.lines x)) (data y)

def AtSecond (v : DataRun n) (V : DataRun (m * n)) : Prop :=
  ∀ (x : Settled' m) (y : Settled' n) (z : Settled' (m * n)), Pair x y z → data (crossed V.lines z) = across (data x) (data (crossed v.lines y))

/-- a family of pairs, every member of `F` with every member of `G` -/
def Pairs (F : Fam m) (G : Fam n) (Q : Fam (m * n)) : Prop := Q.map data = pairs (F.map data) (G.map data)

/-- **K4, in lines crossed.** `C` is the room there is on the context. -/
structure K4 (m n : ℕ) (eps C : ℝ) (T₁ : Outs m → DataRun m) (T₂ : Outs n → DataRun n) (T : Outs (m * n) → DataRun (m * n)) : Prop where
  /-- any two forms are a pair of the context, and any run of either member is there -/
  there : (∀ (x : Settled' m) (y : Settled' n), ∃ z : Settled' (m * n), Pair x y z) ∧ (∀ u : DataRun m, ∃ Uo : DataRun (m * n), AtFirst u Uo) ∧ ∀ v : DataRun n, ∃ V : DataRun (m * n), AtSecond v V
  /-- a run is at one member exactly when its matrix is that member's beside one -/
  is_beside_one : (∀ (u : DataRun m) (Uo : DataRun (m * n)), AtFirst u Uo ↔ does Uo = inFirst n (does u)) ∧ ∀ (v : DataRun n) (V : DataRun (m * n)), AtSecond v V ↔ does V = inSecond m (does v)
  /-- runs of one member are told apart on the context exactly when they are told apart on the member -/
  told_as_alone : (∀ S S' Z Z', List.Forall₂ (AtFirst (n := n)) S Z → List.Forall₂ AtFirst S' Z' → (Same eps T₁ S S' ↔ Same eps T Z Z')) ∧
    ∀ S S' Z Z', List.Forall₂ (AtSecond (m := m)) S Z → List.Forall₂ AtSecond S' Z' → (Same eps T₂ S S' ↔ Same eps T Z Z')
  /-- taking back, doing nothing and the common knock are the same things for the member and for the context -/
  taken_back : (∀ (u : DataRun m) (Uo : DataRun (m * n)), AtFirst u Uo → AtFirst (goBack u) (goBack Uo)) ∧ ∀ (v : DataRun n) (V : DataRun (m * n)), AtSecond v V → AtSecond (goBack v) (goBack V)
  nothing_is_nothing : AtFirst (n := n) (nothing : DataRun m) nothing ∧ AtSecond (m := m) (nothing : DataRun n) nothing
  one_knock : AtFirst (n := n) (knock m) (knock (m * n)) ∧ AtSecond (m := m) (knock n) (knock (m * n))
  /-- the two members' runs go in either order, from any form of the context, a pair or not -/
  either_order : ∀ (u : DataRun m) (v : DataRun n) (Uo V : DataRun (m * n)), AtFirst u Uo → AtSecond v V → ∀ z : Settled' (m * n), data (crossed Uo.lines (crossed V.lines z)) = data (crossed V.lines (crossed Uo.lines z))
  /-- merged, one after another, they are everything the context does, and four times any whole numbers are so many of them -/
  everything : Algebra.adjoin ℝ ({M | ∃ (u : DataRun m) (Uo : DataRun (m * n)), AtFirst u Uo ∧ does Uo = M} ∪ {M | ∃ (v : DataRun n) (V : DataRun (m * n)), AtSecond v V ∧ does V = M}) = ⊤ ∧
    ∀ Z : Matrix (Fin (m * n)) (Fin (m * n)) GaussianInt, ∃ S : List (DataRun (m * n)), (∀ s ∈ S, ∃ (u : DataRun m) (v : DataRun n) (Uo V : DataRun (m * n)), AtFirst u Uo ∧ AtSecond v V ∧ s = V.andThen Uo) ∧
      num S = (4 : ℕ) • Z.map GaussianInt.toComplex
  /-- a trial with both members' runs, and any run after, goes in either order by any rule, draws the same outputs, for the same bill. There is room for it and for what follows -/
  one_bill : ∀ (u : DataRun m) (v : DataRun n) (Uo V w : DataRun (m * n)), AtFirst u Uo → AtSecond v V → ∀ z : Settled' (m * n),
    (∀ ρ : Rule (m * n), (∃ t, Goes ρ (trial [V, Uo, w] z) (z, ∅) t) ∧ ∃ t, Goes ρ (trial [Uo, V, w] z) (z, ∅) t) ∧ drawnIn (trial [V, Uo, w] z) = drawnIn (trial [Uo, V, w] z) ∧
      billOf eps (trial [V, Uo, w] z) = billOf eps (trial [Uo, V, w] z) ∧ ∀ w', billOf eps (trial [Uo, V, w] z ++ w') ≤ C
  /-- a question of one member, asked of pairs, has the share it has of that member alone -/
  as_if_alone : (∀ (L : ℕ) (F : Fam m) (G : Fam n) (Q : Fam (m * n)), Pairs F G Q → number G ≠ 0 → ∀ S Z, List.Forall₂ (AtFirst (n := n)) S Z → shareOne eps T L Q Z = shareOne eps T₁ L F S) ∧
    ∀ (L : ℕ) (F : Fam m) (G : Fam n) (Q : Fam (m * n)), Pairs F G Q → number F ≠ 0 → ∀ S Z, List.Forall₂ (AtSecond (m := m)) S Z → shareOne eps T L Q Z = shareOne eps T₂ L G S
  /-- and nothing the other member does changes it, whatever the context holds -/
  no_word_across : (∀ (L : ℕ) (Q : Fam (m * n)) (v : DataRun n) (V : DataRun (m * n)) S Z, AtSecond v V → List.Forall₂ (AtFirst (m := m) (n := n)) S Z → shareOne eps T L (after [V] Q) Z = shareOne eps T L Q Z) ∧
    ∀ (L : ℕ) (Q : Fam (m * n)) (u : DataRun m) (Uo : DataRun (m * n)) S Z, AtFirst u Uo → List.Forall₂ (AtSecond (m := m) (n := n)) S Z → shareOne eps T L (after [Uo] Q) Z = shareOne eps T L Q Z

end APFSib.Lines
