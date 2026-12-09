/-
APFSib.PairTautThm. Draft, not gated, not reviewed. Sib, session EthanBrooke-01WrrBvt, 2026-12-02.

On whose word: the author, 19:45 Pacific, "yes, lets check this out carefully in lean", to this seat's line
"is there a word that turns the pair's side at a held state?"

What is here, on the tied grid of Paper 6:
1. THE HELD PAIR. The tied pair is wholly at its place on the side opposed of the mark of the pair, and there
   neither way is on a side: each way can gain either side of its own mark.
2. THE STRIKE. From the tied pair, a record of the rule for the first way and then one for the second, along one
   axis, run. Neither keeps a record. After them no side of the mark of the pair is open at any place. The last
   clause is Paper 6's a_tied_pair_carried_apart_along_one_axis, set here as a word of the tied grid.
3. A MAKING BY A WAY DOES NOT STRAIN THE PAIR. After a making by either way at the place, on either side, the
   pair is still wholly at the place on the side opposed.
4. THE PAIR'S RECORD IS ITS OWN. A making of the mark of the pair keeps the pair's record and no way's record.

What is not here: that what keeps the pair on its side against the strike keeps the pair's record. That is the
hinge said of the pair, and it is not typed. Nothing here is said of any declared form of the inputs. The tied
grid is a supplied world.

No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_OnTheTiedGridThePairWhollyAtAPlaceOnASideOfItsMarkAndNeitherWayOnASideThere
import Definitions.Def_APFPaper6_TheTieAsAWord
import Theorems.Thm_APFPaper6_a_mark_of_the_pair_ties_two_ways_and_the_rule_carries_them_apart

set_option autoImplicit false

open APFPaper1.Continuation APFPaper6.TurnRule3 APFPaper6 APFSib.PairTaut

namespace APFSib.PairTautThm

/-- The tied pair is the antisymmetric joint at its place. -/
theorem the_tied_pair_at_its_place (p0 : V3) : TwoWaysGrid.tiedAt p0 p0 p0 = TwoWays.singlet :=
  if_pos ⟨rfl, rfl⟩

/-- Away from its place the tied pair has nothing with both ways at one place. -/
theorem the_tied_pair_away_from_its_place (p0 q : V3) (hq : q ≠ p0) :
    TwoWaysGrid.tiedAt p0 q q = TwoWaysGrid.zeroJ :=
  if_neg (fun c => hq c.1)

/-- Nothing has no side of the mark of the pair open. -/
theorem nothing_has_no_side_of_the_mark_of_the_pair_open (v : Bool) :
    ¬ TwoWaysGrid.pairOpen v TwoWaysGrid.zeroJ := by
  cases v <;> exact fun h => h rfl

/-- THE HELD PAIR. The tied pair is wholly at its place on the side opposed of the mark of the pair, and
neither way is on a side there. -/
theorem the_tied_pair_is_wholly_on_its_side_opposed_and_neither_way_is_on_a_side (p0 : V3) :
    PairWhollyAt p0 false (TwoWaysGrid.tiedAt p0) ∧
      NeitherWayOnASideAt p0 (TwoWaysGrid.tiedAt p0) := by
  have e0 := the_tied_pair_at_its_place p0
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show TwoWaysGrid.pairOpen false (TwoWaysGrid.tiedAt p0 p0 p0)
    rw [e0]
    exact fun h => absurd (congrArg (fun J : TwoWays.Joint2 => J.1.y) h) (by decide)
  · show ¬ TwoWaysGrid.pairOpen true (TwoWaysGrid.tiedAt p0 p0 p0)
    rw [e0]
    exact fun h => h rfl
  · intro q v hq
    show ¬ TwoWaysGrid.pairOpen v (TwoWaysGrid.tiedAt p0 q q)
    rw [the_tied_pair_away_from_its_place p0 q hq]
    exact nothing_has_no_side_of_the_mark_of_the_pair_open v
  · intro w s
    cases w
    · refine ⟨p0, ?_⟩
      show TwoWays.secondOpen s (TwoWaysGrid.tiedAt p0 p0 p0)
      rw [e0]
      cases s
      · exact Or.inl (Or.inl (by decide))
      · exact Or.inr (Or.inl (by decide))
    · refine ⟨p0, ?_⟩
      show TwoWays.firstOpen s (TwoWaysGrid.tiedAt p0 p0 p0)
      rw [e0]
      cases s
      · exact fun h => absurd (congrArg Num4.r h) (by decide)
      · exact fun h => absurd (congrArg Num4.y h) (by decide)

/-- THE STRIKE. From the tied pair, a record of the rule for each way along one axis runs, keeps no record,
leaves the book as it was, and leaves no side of the mark of the pair open at any place. -/
theorem a_record_of_the_rule_for_each_way_runs_from_the_tied_pair_keeps_no_record_and_leaves_no_side_of_the_pair_open
    (j : Fin 3) (p0 : V3) (b : TiedGrid.Rc → Bool) :
    Executes TiedGrid.step
        (Word.cons (TiedGrid.Fr.tick1 (j, j))
          (Word.cons (TiedGrid.Fr.tick2 (j + 1, j)) (Word.nil (j + 1, j + 1))))
        ((b, TwoWaysGrid.tiedAt p0) : TiedGrid.St)
        ((b, TwoWaysGrid.tickSecond (j + 1) (TwoWaysGrid.tickFirst (j + 1) (TwoWaysGrid.tiedAt p0))) :
          TiedGrid.St) ∧
      TiedGrid.kf (TiedGrid.Fr.tick1 (j, j)) = ∅ ∧
      TiedGrid.kf (TiedGrid.Fr.tick2 (j + 1, j)) = ∅ ∧
      ∀ (p : V3) (u : Bool), ¬ TwoWaysGrid.openPairAt p u
        (TwoWaysGrid.tickSecond (j + 1) (TwoWaysGrid.tickFirst (j + 1) (TwoWaysGrid.tiedAt p0))) :=
  ⟨⟨_, ⟨trivial, rfl⟩, _, ⟨trivial, rfl⟩, rfl⟩, rfl, rfl,
    (TwoWaysGrid.a_tied_pair_carried_apart_along_one_axis (j + 1) p0).2⟩

/-- A MAKING BY A WAY DOES NOT STRAIN THE PAIR. After a making by either way at the place, on either side, the
tied pair is still wholly at the place on the side opposed. -/
theorem after_a_making_by_either_way_the_tied_pair_is_still_wholly_on_its_side_opposed (w s : Bool)
    (p0 : V3) :
    PairWhollyAt p0 false (TwoWaysGrid.madeF w p0 s (TwoWaysGrid.tiedAt p0)) := by
  have e0 := the_tied_pair_at_its_place p0
  cases w
  · have e1 : TwoWaysGrid.madeF false p0 s (TwoWaysGrid.tiedAt p0) p0 p0 =
        TwoWays.gainSecond s TwoWays.singlet := by
      show (if p0 = p0 then TwoWays.gainSecond s (TwoWaysGrid.tiedAt p0 p0 p0)
        else TwoWaysGrid.zeroJ) = _
      rw [if_pos rfl, e0]
    have e2 : ∀ q : V3, q ≠ p0 →
        TwoWaysGrid.madeF false p0 s (TwoWaysGrid.tiedAt p0) q q = TwoWaysGrid.zeroJ :=
      fun q hq => if_neg hq
    refine ⟨?_, ?_, ?_⟩
    · show TwoWaysGrid.pairOpen false (TwoWaysGrid.madeF false p0 s (TwoWaysGrid.tiedAt p0) p0 p0)
      rw [e1]
      cases s
      · exact fun h => absurd (congrArg (fun J : TwoWays.Joint2 => J.1.y) h) (by decide)
      · exact fun h => absurd (congrArg (fun J : TwoWays.Joint2 => J.2.r) h) (by decide)
    · show ¬ TwoWaysGrid.pairOpen true (TwoWaysGrid.madeF false p0 s (TwoWaysGrid.tiedAt p0) p0 p0)
      rw [e1]
      cases s <;> exact fun h => h rfl
    · intro q v hq
      show ¬ TwoWaysGrid.pairOpen v (TwoWaysGrid.madeF false p0 s (TwoWaysGrid.tiedAt p0) q q)
      rw [e2 q hq]
      exact nothing_has_no_side_of_the_mark_of_the_pair_open v
  · have e1 : TwoWaysGrid.madeF true p0 s (TwoWaysGrid.tiedAt p0) p0 p0 =
        TwoWays.gainFirst s TwoWays.singlet := by
      show (if p0 = p0 then TwoWays.gainFirst s (TwoWaysGrid.tiedAt p0 p0 p0)
        else TwoWaysGrid.zeroJ) = _
      rw [if_pos rfl, e0]
    have e2 : ∀ q : V3, q ≠ p0 →
        TwoWaysGrid.madeF true p0 s (TwoWaysGrid.tiedAt p0) q q = TwoWaysGrid.zeroJ :=
      fun q hq => if_neg hq
    refine ⟨?_, ?_, ?_⟩
    · show TwoWaysGrid.pairOpen false (TwoWaysGrid.madeF true p0 s (TwoWaysGrid.tiedAt p0) p0 p0)
      rw [e1]
      cases s
      · exact fun h => absurd (congrArg (fun J : TwoWays.Joint2 => J.2.r) h) (by decide)
      · exact fun h => absurd (congrArg (fun J : TwoWays.Joint2 => J.1.y) h) (by decide)
    · show ¬ TwoWaysGrid.pairOpen true (TwoWaysGrid.madeF true p0 s (TwoWaysGrid.tiedAt p0) p0 p0)
      rw [e1]
      cases s <;> exact fun h => h rfl
    · intro q v hq
      show ¬ TwoWaysGrid.pairOpen v (TwoWaysGrid.madeF true p0 s (TwoWaysGrid.tiedAt p0) q q)
      rw [e2 q hq]
      exact nothing_has_no_side_of_the_mark_of_the_pair_open v

/-- THE PAIR'S RECORD IS ITS OWN. A making of the mark of the pair keeps the pair's record and no way's
record. -/
theorem a_making_of_the_mark_of_the_pair_keeps_the_pairs_record_and_no_ways (c : TiedGrid.Ctx) (p : V3)
    (u : Bool) :
    TiedGrid.kf (TiedGrid.Fr.mkPair c p u) = {TiedGrid.pairRec c p u} ∧
      ∀ (w : Bool) (c' : TiedGrid.Ctx) (p' : V3) (s : Bool),
        TiedGrid.wayRec w c' p' s ∉ TiedGrid.kf (TiedGrid.Fr.mkPair c p u) := by
  refine ⟨rfl, fun w c' p' s h => ?_⟩
  exact absurd (Finset.mem_singleton.mp h) (by simp [TiedGrid.wayRec, TiedGrid.pairRec])

end APFSib.PairTautThm
