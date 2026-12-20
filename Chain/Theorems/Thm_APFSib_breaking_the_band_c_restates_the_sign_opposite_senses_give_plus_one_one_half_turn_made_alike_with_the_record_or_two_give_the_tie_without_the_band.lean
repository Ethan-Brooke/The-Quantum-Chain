/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_breaking_the_band_c_restates_the_sign_opposite_senses_give_plus_one_one_half_turn_made_alike_with_the_record_or_two_give_the_tie_without_the_band
title: Breaking the band. Condition (c) at one band restates the sign; turned with opposite senses the band gives
 plus one; one half turn made alike, with the record, or two, give the tie without the band
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 04:27: "Yes, then let's try to break this", of Closet bc59a30.
status: theorems on supplied definitions: Num4, opOn, actFirst, actSecond, jcmul, singlet, choiJoint, gainPair,
 zeroJ, swapJ (APFPaper6), five definition files of Sib's (f8b239d, f365280, b45caa3, a9b1cf7, bc59a30) copied
 byte for byte, and this packet's headTurnBack, rigidOpposite and otherHalfTurn. Research under record 196; no
 count change.
statement: in words.
 1. Given bc59a30's (a) and (b), the band rotated onto itself has the band's amplitude times minus the sign. So
    (c) at one band says exactly that (1 + s) times the band's amplitude is nought: at that band it restates the
    conclusion, and the theorem is as strong as the reason for (c).
 2. Turned with opposite senses, the band returns with its copies exchanged and no full turn. Then the same
    invariance gives s = +1. The band needs both copies turned by the same J.
 3. The heading turn J and the second half turn K are moves of a way (opOn); each taken twice is minus one, and
    they anticommute.
 4. A joint kept by J made alike on both ways and wholly opposed along the reading axis is a multiple of the tied
    pair. No band and no exchange sign are used.
 5. A joint kept by J and by K, each made alike on both ways, is a multiple of the tied pair; the tied pair is kept
    by both. No band, no exchange sign and no record are used.
 6. One half turn alone selects nothing: the joint on one heading, choiJoint, is kept by J made alike and by the
    exchange, is not opposed along the reading axis, and K made alike negates it.
note: What it shows. The band's algebra stands (bc59a30, statements 1, 2, 4 to 8), but its force is in (c), which
 at one band is the sign restated (1). The weight lies in an invariance: the occupant's joint unchanged by a half
 turn of both copies about the axis square to the reading axis. With the record, that gives the tie (4), and with
 a second axis it gives the tie without the record (5); the band and the exchange sign are not needed for either.
 One axis without the record does not (6). So the Möbius route comes back to Sib 575's (a), isotropy. The band
 also needs both copies turned with one sense (2), which record 200's one orientation may supply; that reading is
 the Auditor's to check. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheHeadingTurnBackThePairTurnedWithOppositeSensesAndTheSecondHalfTurn
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.BreakingTheBand

open APFPaper6.TurnRule3 APFPaper6.TwoWays APFPaper6.TwoWaysGrid APFSib.Exclusion APFSib.TheBand
  APFSib.ExchangeSector

/-- 1. Given (a) and (b), the band rotated onto itself has the band's amplitude times minus the sign; so (c) at
one band says (1 + s) times its amplitude is nought. -/
theorem condition_c_at_one_band_restates_the_sign {P R : Type} [CommRing R]
    (ψ : P × Num4 → P × Num4 → R) (s : R)
    (hexch : ∀ c d, ψ d c = s * ψ c d)
    (hodd : ∀ x g d, ψ (x, neg4 g) d = -ψ (x, g) d)
    (x1 x2 : P) (f : Num4) :
    ψ (rigidHalfTurn (band x1 x2 f)).1 (rigidHalfTurn (band x1 x2 f)).2 =
        -s * ψ (band x1 x2 f).1 (band x1 x2 f).2 ∧
      (ψ (rigidHalfTurn (band x1 x2 f)).1 (rigidHalfTurn (band x1 x2 f)).2 =
          ψ (band x1 x2 f).1 (band x1 x2 f).2 ↔
        (1 + s) * ψ (band x1 x2 f).1 (band x1 x2 f).2 = 0) := by
  have key : ψ (rigidHalfTurn (band x1 x2 f)).1 (rigidHalfTurn (band x1 x2 f)).2 =
      -s * ψ (band x1 x2 f).1 (band x1 x2 f).2 := by
    have hb : rigidHalfTurn (band x1 x2 f) = ((x2, headTurn f), (x1, neg4 f)) := by
      simp [rigidHalfTurn, band, headTurn, neg4]
    rw [hb]
    simp only [band]
    rw [hexch (x1, neg4 f) (x2, headTurn f), hodd]
    ring
  refine ⟨key, ?_⟩
  rw [key]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- 2. Turned with opposite senses, the band returns with no full turn, and the invariance gives s = +1. -/
theorem turned_with_opposite_senses_the_band_gives_plus_one {P R : Type} [CommRing R] [IsDomain R]
    (ψ : P × Num4 → P × Num4 → R) (s : R)
    (hexch : ∀ c d, ψ d c = s * ψ c d)
    (x1 x2 : P) (f : Num4)
    (hloop : ψ (rigidOpposite (band x1 x2 f)).1 (rigidOpposite (band x1 x2 f)).2 =
      ψ (band x1 x2 f).1 (band x1 x2 f).2)
    (hne : ψ (x1, f) (x2, headTurn f) ≠ 0) :
    rigidOpposite (band x1 x2 f) = ((x2, headTurn f), (x1, f)) ∧ s = 1 := by
  have hr : rigidOpposite (band x1 x2 f) = ((x2, headTurn f), (x1, f)) := by
    simp [rigidOpposite, band, headTurn, headTurnBack]
  refine ⟨hr, ?_⟩
  rw [hr] at hloop
  simp only [band] at hloop
  rw [hexch (x1, f) (x2, headTurn f)] at hloop
  have h : (s - 1) * ψ (x1, f) (x2, headTurn f) = 0 := by linear_combination hloop
  have h1 : s - 1 = 0 := (mul_eq_zero.mp h).resolve_right hne
  linear_combination h1

/-- 3. J and K are moves of a way; each twice is minus one; they anticommute. -/
theorem the_two_half_turns_are_moves_each_twice_minus_one_and_they_anticommute (q : Num4) :
    headTurn q = opOn ⟨0, 0, 1, 0⟩ ⟨-1, 0, 0, 0⟩ q ∧ otherHalfTurn q = opOn ⟨0, -1, 0, 0⟩ ⟨0, 0, 0, 1⟩ q ∧
      otherHalfTurn (otherHalfTurn q) = neg4 q ∧ headTurn (otherHalfTurn q) = neg4 (otherHalfTurn (headTurn q)) := by
  obtain ⟨r, x, y, z⟩ := q
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [headTurn, otherHalfTurn, opOn, nadd, cmul, neg4]

/-- 4. Kept by J made alike and wholly opposed along the reading axis: the tied pair. -/
theorem kept_by_one_half_turn_made_alike_and_opposed_is_the_tied_pair (X : Joint2)
    (hJ : bothAlike ⟨0, 0, 1, 0⟩ ⟨-1, 0, 0, 0⟩ X = X) (ho : gainPair true X = zeroJ) :
    ∃ c1 c2 : ℤ, X = jcmul c1 c2 singlet := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := X
  simp [gainPair, zeroJ] at ho
  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := ho
  simp [bothAlike, actFirst, actSecond, opOn, nadd, cmul] at hJ
  refine ⟨c, d, ?_⟩
  simp [jcmul, cmul, singlet]
  omega

/-- 5. Kept by J and by K, each made alike: the tied pair; and the tied pair is kept by both. -/
theorem kept_by_two_half_turns_made_alike_is_the_tied_pair (X : Joint2) :
    (bothAlike ⟨0, 0, 1, 0⟩ ⟨-1, 0, 0, 0⟩ X = X → bothAlike ⟨0, -1, 0, 0⟩ ⟨0, 0, 0, 1⟩ X = X →
      ∃ c1 c2 : ℤ, X = jcmul c1 c2 singlet) ∧
    (bothAlike ⟨0, 0, 1, 0⟩ ⟨-1, 0, 0, 0⟩ singlet = singlet ∧
      bothAlike ⟨0, -1, 0, 0⟩ ⟨0, 0, 0, 1⟩ singlet = singlet) := by
  refine ⟨fun hJ hK => ?_, ?_, ?_⟩
  · obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := X
    simp [bothAlike, actFirst, actSecond, opOn, nadd, cmul] at hJ hK
    refine ⟨c, d, ?_⟩
    simp [jcmul, cmul, singlet]
    omega
  · simp [bothAlike, actFirst, actSecond, opOn, nadd, cmul, singlet]
  · simp [bothAlike, actFirst, actSecond, opOn, nadd, cmul, singlet]

/-- 6. One half turn alone selects nothing: choiJoint is kept by J made alike and by the exchange, is not opposed,
and K made alike negates it. -/
theorem one_half_turn_alone_selects_nothing :
    bothAlike ⟨0, 0, 1, 0⟩ ⟨-1, 0, 0, 0⟩ choiJoint = choiJoint ∧ swapJ choiJoint = choiJoint ∧
      gainPair true choiJoint ≠ zeroJ ∧ bothAlike ⟨0, -1, 0, 0⟩ ⟨0, 0, 0, 1⟩ choiJoint = negJ choiJoint := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [bothAlike, actFirst, actSecond, opOn, nadd, cmul, choiJoint]
  · simp [swapJ, choiJoint]
  · simp [gainPair, zeroJ, choiJoint]
  · simp [bothAlike, actFirst, actSecond, opOn, nadd, cmul, choiJoint, negJ]

end APFSib.BreakingTheBand
