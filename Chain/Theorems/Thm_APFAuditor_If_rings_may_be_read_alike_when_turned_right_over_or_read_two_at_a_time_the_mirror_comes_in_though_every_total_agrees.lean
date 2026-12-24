/-
name: APFAuditor_If_rings_may_be_read_alike_when_turned_right_over_or_read_two_at_a_time_the_mirror_comes_in_though_every_total_agrees
title: If rings may be read alike when turned right over, or read two at a time, the mirror comes in though every total agrees
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 300 (Closet auditor/300), 23 December 2026, 13:21, her answer to Sib 670; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. bitAt, direct, nativeStep, returnsChanged: a ring for every input, which a full round can turn over.
 2. anyTable, mirrorTable: sixteen such rings give any table.
 3. coupled: a reader that sees two rings together gives the mirror.
note: So the readings of row 4754 are of each ring by itself, added. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_ARingThatFollowsAnyInputOfThePairAndTheMirrorAsATable
import Theorems.Thm_APFAuditor_If_only_the_total_of_a_fixed_signed_sum_of_rings_agrees_at_equal_ends_of_two_the_rings_that_a_round_turns_over_cancel_and_those_left_stand_by_how_the_two_stand
import Definitions.Def_APFAuditor_RunsOfStepsOfEitherOfTwoAndRingsThatFollowThem

set_option autoImplicit false

namespace APFAuditor.Bounds300

open APFAuditor.Paths300 APFSib.PutTogether APFSib.ThisIsAdditivity APFSib.Proposition

open APFSib.TheCalculussRing APFCalculus LawsOfForm

theorem bitAt (f : Pair → Bool) (p : Hist) : bit (traceBit f p) = f (pos p) := by
  cases p with
  | nil => change (f (rest,rest) ^^ false) = f (rest,rest); simp
  | cons b p =>
    have alg : ∀ q : Stand, ∀ e : Bool, bit (if bit q = e then q else knock q) = e := by decide
    rw [traceBit]
    exact alg _ _

theorem direct (f : Pair → Bool) : Direct (traceBit f) := by
  constructor
  · intro b p
    simp only [traceBit]
    split <;> simp
  · intro p q e
    rw [bitAt,bitAt,e]

theorem nativeStep (f : Pair → Bool) (p : Hist) (b : Bool) :
    let a := !(f (pos p))
    let s := restAt (traceBit f p)
    eightStep a s = s ∧ restAt (traceBit f (b::p)) =
      if f (pos (b::p)) = f (pos p) then s else (turn (a,s)).2 := by
  have alg : ∀ q : Stand, ∀ e : Bool, eightStep (!(bit q)) (restAt q) = restAt q ∧
      restAt (if bit q = e then q else knock q) =
        if e = bit q then restAt q else (turn (!(bit q),restAt q)).2 := by decide
  dsimp only
  simp only [traceBit]
  rw [← bitAt f p]
  exact alg _ _

/-- A complete revolution may reverse the ring despite identical member ends. -/
theorem returnsChanged :
    let h : Hist := [true,true,true,true]
    let z := traceBit (fun v => v.1.1)
    pos h = pos [] ∧ z h = reverse (z []) ∧ z h ≠ z [] := by decide

/-- If opposite rests may be read alike, indicator readings reproduce
any singleton table. The sum descends while individual rings need not. -/
theorem anyTable {G : Type} [AddCommGroup G] (F : Pair → G) :
    ∃ (z : Pair → Hist → Stand) (read : Pair → Stand → G),
    (∀ v, Direct (z v)) ∧ (∀ v q, read v (reverse q) = read v q) ∧
    ∀ p, (∑ v : Pair, read v (z v p)) = F (pos p) := by
  refine ⟨fun v => traceBit (fun x => decide (x = v)), fun v s => if bit s then F v else 0,
    fun _ => direct _,?_,?_⟩
  · intro v q
    dsimp only
    rw [show bit (reverse q) = bit q from (by decide : ∀ a, bit (reverse a) = bit a) q]
  · intro p
    simp [bitAt]

theorem mirrorTable :
    ReadsEach mirror ∧ ¬ OfRingsRead mirror ∧
    (∃ (z : Pair → Hist → Stand) (read : Pair → Stand → GaussianInt),
    (∀ v, Direct (z v)) ∧ ∀ p, (∑ v : Pair, read v (z v p)) =
        mirror {((),(pos p).1)} {((),(pos p).2)}) := by
  have h : ReadsEach mirror := without_a_forward_ring.1
  obtain ⟨z,φ,d,_,e⟩ := anyTable (fun v => mirror {((),v.1)} {((),v.2)})
  refine ⟨h,?_,z,φ,d,e⟩
  intro o
  have tors : ∀ g : GaussianInt, g + g = 0 → g = 0 := by
    intro g neg
    rw [← two_mul] at neg
    exact (mul_eq_zero.mp neg).resolve_left (by decide)
  have m := nothing_tells_which_stepped tors _ h o () () rest rest
  simp only [mirror,number,Multiset.map_singleton,Multiset.sum_singleton,if_true] at m
  revert m
  decide

/-- A decoder allowed to look at two rings together is stronger than the
sum of per-ring decoders. The two projections each obey Between. -/
theorem coupled :
    Between (fun x _ => x) ∧ Between (fun _ y => y) ∧
    (∀ x y, mirror {((),x)} {((),y)} = num x * star (num y)) ∧
    ReadsEach mirror ∧ ¬ OfRingsRead mirror := by
  refine ⟨⟨fun _ _ => Or.inr rfl, fun _ _ => Or.inl rfl⟩,
    ⟨fun _ _ => Or.inl rfl, fun _ _ => Or.inr rfl⟩,?_,mirrorTable.1,mirrorTable.2.1⟩
  intro x y
  simp [mirror,number]

end APFAuditor.Bounds300
