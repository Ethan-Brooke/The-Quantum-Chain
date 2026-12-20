/-
APF Foundation Ledger — theorem node DRAFT (Sib, 2026-12-18; not gated, not reviewed)
name: APFSib_on_the_half_twisted_band_the_band_rotated_onto_itself_gives_the_exchange_the_sign_of_a_full_turn_minus_one_for_the_way_plus_one_for_a_frame_kept
title: On the half-twisted band, the band rotated onto itself gives the exchange the sign of a full turn: minus one
 for the way, plus one for a frame a full turn keeps
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author to Sib, 2026-12-18 04:17: "Yes, then let's try the Möbius strip". Closet b45caa3 and a9b1cf7:
 exclusion is the exchange sign -1, and no word of moves made alike on both ways selects it. The route tried here
 is the topological one (Finkelstein and Rubinstein; the belt trick): an exchange of two framed copies that can be
 carried into a full turn of one of them.
status: theorems on supplied definitions: Num4 (APFPaper6), b45caa3's headTurn (copied byte for byte with its two
 supplier files) and this packet's neg4, band and rigidHalfTurn. Statements 2 and 3 are conditionals: their
 hypotheses are named below and are not on file. Research under record 196; no count change.
statement: in words.
 1. The heading turn taken twice negates a way's number.
 2. The band rotated onto itself. Turned a half turn as one body, the two copies at the ends of a half-twisted band
    come back at each other's places, with the first copy's frame turned once round. Listed by place, the band
    returns with its first frame negated, its copies' names exchanged.
 3. (Spin and statistics on the band.) Let an amplitude of two copies take values in an integral domain. Suppose:
    (a) exchanging the copies' names multiplies it by s;
    (b) negating either copy's frame negates it, so a full turn of a way gives -1;
    (c) the band rotated onto itself leaves it unchanged;
    (d) it is not nought on the band.
    Then s = -1.
 4. (The control.) If instead negating a frame leaves the amplitude unchanged, a full turn giving +1, the same band
    gives s = +1.
 5. (Why the half twist.) The heading turn moves every frame but nought, so two copies with the same frame are not
    brought back onto themselves by the half turn of the pair. The band's half twist is what makes the half turn a
    symmetry of the pair.
 6. (The hypotheses of 3 can all hold.) antiAmp meets (a) with s = -1, (b), (c) for every band, and (d) on the band
    of ⟨1, 0, 0, 0⟩.
 7. (So can those of 4.) evenAmp meets (a) with s = +1, the even law, (c) for every band, and (d) on the same band.
 8. (What (c) asks of an amplitude that reads only the frames.) If such an amplitude is kept when both frames are
    turned by J, a half turn of the pair as one body, then (c) holds on every band. So for it, (c) is
    invariance under that half turn, and (d) is that the pair is found at the two ends of a half-twisted band.
note: What it shows. Given (a) to (d), the exchange sign is the sign of a full turn, which on a way is -1 (1). This
 is the topological spin-statistics argument, here on a band whose half twist is J, the author's Möbius strip.
 With s = -1 for the kind, b45caa3 (statement 4) gives the tied pair at one place, with exclusion and the opposed
 side. Not on file: (a) that the two ways are copies of one kind with one exchange sign; (c) that the band rotated
 onto itself leaves the amplitude unchanged, which is the topological premise; and the reading of J as a half turn
 of space (P8, by hand). On file: (b)'s sign, as J twice is -1 (record 104's "the same with a sign turned"; the
 master's strip row). Unlike the codebank's route, nothing here needs Lorentz covariance or positive energy. No
 lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
 No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TwoCopiesAtTheEndsOfAHalfTwistedBandAndTheBandRotatedOntoItself
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false

namespace APFSib.TheBand

open APFPaper6.TurnRule3 APFSib.Exclusion

/-- 1. The heading turn taken twice negates a way's number. -/
theorem the_heading_turn_twice_negates_a_way (f : Num4) : headTurn (headTurn f) = neg4 f := by
  simp [headTurn, neg4]

/-- 2. The band rotated onto itself returns with its first frame negated and its copies' names exchanged. -/
theorem the_band_rotated_onto_itself_returns_with_the_first_frame_turned_once_round {P : Type} (x1 x2 : P)
    (f : Num4) : rigidHalfTurn (band x1 x2 f) = ((x2, headTurn f), (x1, neg4 f)) := by
  simp [rigidHalfTurn, band, the_heading_turn_twice_negates_a_way]

/-- 3. Spin and statistics on the band: the exchange sign is -1. -/
theorem spin_and_statistics_on_the_band {P R : Type} [CommRing R] [IsDomain R]
    (ψ : P × Num4 → P × Num4 → R) (s : R)
    (hexch : ∀ c d, ψ d c = s * ψ c d)
    (hodd : ∀ x g d, ψ (x, neg4 g) d = -ψ (x, g) d)
    (x1 x2 : P) (f : Num4)
    (hloop : ψ (rigidHalfTurn (band x1 x2 f)).1 (rigidHalfTurn (band x1 x2 f)).2 =
      ψ (band x1 x2 f).1 (band x1 x2 f).2)
    (hne : ψ (x1, f) (x2, headTurn f) ≠ 0) : s = -1 := by
  rw [the_band_rotated_onto_itself_returns_with_the_first_frame_turned_once_round] at hloop
  simp only [band] at hloop
  rw [hexch (x1, neg4 f) (x2, headTurn f), hodd] at hloop
  have h : (1 + s) * ψ (x1, f) (x2, headTurn f) = 0 := by linear_combination -hloop
  have h1 : 1 + s = 0 := (mul_eq_zero.mp h).resolve_right hne
  linear_combination h1

/-- 4. The control: where a full turn keeps a frame, the band gives the exchange sign +1. -/
theorem where_a_full_turn_keeps_the_frame_the_band_gives_plus_one {P R : Type} [CommRing R] [IsDomain R]
    (ψ : P × Num4 → P × Num4 → R) (s : R)
    (hexch : ∀ c d, ψ d c = s * ψ c d)
    (heven : ∀ x g d, ψ (x, neg4 g) d = ψ (x, g) d)
    (x1 x2 : P) (f : Num4)
    (hloop : ψ (rigidHalfTurn (band x1 x2 f)).1 (rigidHalfTurn (band x1 x2 f)).2 =
      ψ (band x1 x2 f).1 (band x1 x2 f).2)
    (hne : ψ (x1, f) (x2, headTurn f) ≠ 0) : s = 1 := by
  rw [the_band_rotated_onto_itself_returns_with_the_first_frame_turned_once_round] at hloop
  simp only [band] at hloop
  rw [hexch (x1, neg4 f) (x2, headTurn f), heven] at hloop
  have h : (s - 1) * ψ (x1, f) (x2, headTurn f) = 0 := by linear_combination hloop
  have h1 : s - 1 = 0 := (mul_eq_zero.mp h).resolve_right hne
  linear_combination h1

/-- 5. The heading turn moves every frame but nought. -/
theorem the_heading_turn_moves_every_frame_but_nought (f : Num4) (hf : f ≠ ⟨0, 0, 0, 0⟩) : headTurn f ≠ f := by
  intro h
  apply hf
  obtain ⟨r, x, y, z⟩ := f
  simp only [headTurn, Num4.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [Num4.mk.injEq]
  omega

/-- 6. The hypotheses of statement 3 can all hold. -/
theorem the_hypotheses_of_spin_and_statistics_on_the_band_can_all_hold {P : Type} (x1 x2 : P) :
    (∀ c d : P × Num4, antiAmp d c = -1 * antiAmp c d) ∧
      (∀ (x : P) (g : Num4) (d : P × Num4), antiAmp (x, neg4 g) d = -antiAmp (x, g) d) ∧
      (∀ f : Num4, antiAmp (rigidHalfTurn (band x1 x2 f)).1 (rigidHalfTurn (band x1 x2 f)).2 =
        antiAmp (band x1 x2 f).1 (band x1 x2 f).2) ∧
      antiAmp (x1, (⟨1, 0, 0, 0⟩ : Num4)) (x2, headTurn ⟨1, 0, 0, 0⟩) ≠ 0 := by
  refine ⟨fun c d => ?_, fun x g d => ?_, fun f => ?_, ?_⟩
  · simp only [antiAmp]; ring
  · simp only [antiAmp, neg4]; ring
  · simp only [antiAmp, rigidHalfTurn, band, headTurn]; ring
  · simp [antiAmp, headTurn]

/-- 7. The hypotheses of statement 4 can all hold. -/
theorem the_hypotheses_of_the_control_can_all_hold {P : Type} (x1 x2 : P) :
    (∀ c d : P × Num4, evenAmp d c = 1 * evenAmp c d) ∧
      (∀ (x : P) (g : Num4) (d : P × Num4), evenAmp (x, neg4 g) d = evenAmp (x, g) d) ∧
      (∀ f : Num4, evenAmp (rigidHalfTurn (band x1 x2 f)).1 (rigidHalfTurn (band x1 x2 f)).2 =
        evenAmp (band x1 x2 f).1 (band x1 x2 f).2) ∧
      evenAmp (x1, (⟨1, 0, 0, 0⟩ : Num4)) (x2, headTurn ⟨1, 0, 0, 0⟩) ≠ 0 := by
  refine ⟨fun c d => ?_, fun x g d => ?_, fun f => ?_, ?_⟩
  · simp only [evenAmp]; ring
  · simp only [evenAmp, neg4]; ring
  · simp only [evenAmp, rigidHalfTurn, band, headTurn]; ring
  · simp [evenAmp, headTurn]

/-- 8. For an amplitude reading only the frames and kept by the half turn of both frames, (c) holds on every
band. -/
theorem for_an_amplitude_of_the_frames_kept_by_the_half_turn_the_band_rotated_onto_itself_keeps_it
    {P R : Type} (B : Num4 → Num4 → R) (hJ : ∀ u v, B (headTurn u) (headTurn v) = B u v)
    (x1 x2 : P) (f : Num4) :
    (fun c d : P × Num4 => B c.2 d.2) (rigidHalfTurn (band x1 x2 f)).1 (rigidHalfTurn (band x1 x2 f)).2 =
      (fun c d : P × Num4 => B c.2 d.2) (band x1 x2 f).1 (band x1 x2 f).2 := by
  simp only [rigidHalfTurn, band]
  exact hJ f (headTurn f)

end APFSib.TheBand
