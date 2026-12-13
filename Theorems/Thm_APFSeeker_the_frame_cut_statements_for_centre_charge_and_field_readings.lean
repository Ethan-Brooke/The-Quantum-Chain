/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 155
name: APFSeeker_the_frame_cut_statements_for_centre_charge_and_field_readings
title: Frame cut in the centre charge and field readings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 155, FrameCut155.lean and its original source and build records.
statement: The six-link signed sum is unchanged by every one-neighbor rephasing of even links iff the proposed edge-charge calibration is constant.
-/
import Definitions.Def_APFSeeker_TheFrameCutForCentreChargeAndFieldReadings

set_option autoImplicit false

open APFPaper1.Continuation APFOne APFOne.Quarter APFPaper6.TurnRule3

open APFPaper6.MarkGrid (ahead behind)

open APFOne.TicksBeforePair (site)

open Seeker.Frame154 (present)

namespace Seeker.FrameCut155

theorem shift (L : LinksQ) (a : ZMod 4) :
    rawCut (turnLinksAll (neighbor a) L) site = rawCut L site + a := by
  simp [rawCut, turnLinksAll, APFSib.Links.turnLinks, neighbor, site, ahead, behind,
    APFPaper6.TurnRule3.V3.mk.injEq]
  abel

/-- Every value occurs at the same named cut without changing the
physical presentation class, even for nonconstant initial connections. -/
theorem onto (L : LinksQ) (target : ZMod 4) :
    ∃ a : ZMod 4, rawCut (turnLinksAll (neighbor a) L) site = target := by
  refine ⟨target - rawCut L site, ?_⟩
  rw [shift]
  abel

theorem profiles {c : Ctx} (s : St c) (C : NNReal) (a : ZMod 4) :
    let x := present [] s
    let y := present [(true, neighbor a)] s
    rawCut x.1.2.1 site = 0 ∧ rawCut y.1.2.1 site = a ∧
    (∀ i j p, loopCount y.1.2.1 i j p = loopCount x.1.2.1 i j p) ∧
    (∀ w, InClassQO C c x w ↔ InClassQO C c y w) := by
  refine ⟨by simp [rawCut, present, evenQO, evenQ], ?_, ?_, ?_⟩
  · change rawCut (turnLinksAll (neighbor a) (fun _ _ => 0)) site = a
    rw [shift]
    simp [rawCut]
  · intro i j p
    exact (no_turn_changes_a_loop_count true (neighbor a) (evenQO s).1 i j p).1
  · intro w
    exact (Frame154.admitted C [] s w).trans (Frame154.admitted C [(true, neighbor a)] s w).symm

/-- Equality of entire budgeted continuation profiles cannot support this raw
singleton-cut reading, even among the presentations of one original room. -/
theorem noProfileReading {c : Ctx} (s : St c) (C : NNReal) :
    ¬ ∃ read : (WordFrom Fr c → Prop) → ZMod 4, ∀ gs : Frame154.Choices,
      read (InClassQO C c (present gs s)) = rawCut (present gs s).1.2.1 site := by
  rintro ⟨read, fit⟩
  obtain ⟨zero, one, _, obs⟩ := profiles s C 1
  have same : InClassQO C c (present [] s) = InClassQO C c (present [(true, neighbor 1)] s) :=
    funext fun w => propext (obs w)
  have eq := congrArg read same
  rw [fit, fit, zero, one] at eq
  exact (by decide : (0 : ZMod 4) ≠ 1) eq

theorem recoded {A : Type*} [AddCommGroup A] (f : ZMod 4 → A) (a : ZMod 4) :
    codedCut f (turnLinksAll (neighbor a) (fun _ _ => 0)) = f a - f 0 := by
  simp [codedCut, turnLinksAll, APFSib.Links.turnLinks, neighbor, site, ahead, behind,
    APFPaper6.TurnRule3.V3.mk.injEq]

/-- The six-link signed sum is unchanged by every one-neighbor rephasing of
even links iff the proposed edge-charge calibration is constant. -/
theorem invariantIffConstant {A : Type*} [AddCommGroup A] (f : ZMod 4 → A) :
    (∀ a, codedCut f (turnLinksAll (neighbor a) (fun _ _ => 0)) =
      codedCut f (fun _ _ => 0)) ↔ ∀ a, f a = f 0 := by
  constructor
  · intro h a
    have eq := h a
    rw [recoded] at eq
    simpa [codedCut, sub_eq_zero] using eq
  · intro h a
    rw [recoded, h a]
    simp [codedCut]

end Seeker.FrameCut155
