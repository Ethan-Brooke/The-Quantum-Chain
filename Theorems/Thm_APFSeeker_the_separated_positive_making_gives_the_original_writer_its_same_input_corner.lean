/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_separated_positive_making_gives_the_original_writer_its_same_input_corner
title: A separated positive making supplies the original writer's signed home return
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on original execution, Paper 5 Supplement v7.33 on joint input, and the original native two-way field, positive making and opposed pair writer.
status: Both specified original launches with the separated positive making before the unchanged service.
statement: The prewrite acquisition has one stated full spatial output. Its five remaining ticks prepare a definite home pair. The six native service ticks bring both quadratures into the selected corner of the opposed write, and the keeper retains its weight of 128.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheSecondWayPrewriteReturnFromItsSeparatedPositiveSite
import Theorems.Thm_APFSeeker_the_tube_corner_at_one_hundred_twenty_eight_requires_two_signed_components

set_option autoImplicit false
open APFPaper6 APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)

namespace Seeker.Match128

private theorem stepOff (k : Fin 3) (F : JField) (p : V3)
    (off : ∀ q, F p q = zeroJ) : ∀ q, tickSecond k F p q = zeroJ := by
  intro q
  simp [tickSecond,MarkGrid.tickField,off,zeroJ,MarkWorld.relay]

private theorem launchOff (b : Bool) (m : Memory) (p : V3) (h : p ≠ site) :
    ∀ q, (atMake b m).1.2 p q = zeroJ := by
  change ∀ q, tickSecond 1 (tickSecond 0 (tickSecond 2 (tickSecond 1
    (tickSecond 0 (tickSecond 2 (tickSecond 1
      (onlyAtJ site site (FirstPairRecord.rawJoint b)))))))) p q = _
  iterate 7 apply stepOff
  intro q
  simp [onlyAtJ,h]

private theorem sourceValue128 (b : Bool) (m : Memory) :
    (atMake b m).1.2 site source =
      if b then (⟨2,2,0,0⟩,⟨2,2,0,0⟩) else (⟨-2,2,0,0⟩,⟨2,-2,0,0⟩) := by
  change tickSecond 1 (tickSecond 0 (tickSecond 2 (tickSecond 1
    (tickSecond 0 (tickSecond 2 (tickSecond 1
      (onlyAtJ site site (FirstPairRecord.rawJoint b)))))))) site source = _
  cases b <;> decide +kernel

theorem firstOpen128 (b : Bool) (m : Memory) : runs make (atMake b m) := by
  change openSecondAt source true _
  refine ⟨site, ?_⟩
  rw [sourceValue128]
  cases b <;> simp [TwoWays.secondOpen, MarkWorld.SideOpen]

theorem madeAtSource128 (b : Bool) (m : Memory) :
    (act make (atMake b m)).1.2 = onlyAtJ site source
      (if b then (⟨2,2,0,0⟩,⟨2,2,0,0⟩) else (⟨-2,2,0,0⟩,⟨2,-2,0,0⟩)) := by
  funext p q
  change madeSecondF source true (atMake b m).1.2 p q = _
  by_cases hq : q = source
  · subst q
    by_cases hp : p = site
    · subst p
      rw [madeSecondF,if_pos rfl,onlyAtJ,if_pos ⟨rfl,rfl⟩,sourceValue128]
      cases b <;> rfl
    · simp [madeSecondF,onlyAtJ,hp,launchOff b m p hp,TwoWays.gainSecond,MarkWorld.partOn,zeroJ]
  · simp [madeSecondF,onlyAtJ,hq]

theorem preparedHome128 (b : Bool) (m : Memory) :
    (prepared b m).1.2 site site = if b then (⟨-2,-2,2,-2⟩,⟨-2,-2,2,-2⟩)
      else (⟨2,-2,2,2⟩,⟨-2,2,-2,-2⟩) := by
  change tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2
    (act make (atMake b m)).1.2)))) site site = _
  rw [madeAtSource128]
  cases b <;> decide +kernel

/-- The field fed to the six ticks actually occupies a second spatial pair. -/
theorem preparedOffsite128 (b : Bool) (m : Memory) :
    Seeker.Corner126.score ((prepared b m).1.2 site ⟨0,0,2⟩) true true = 32 := by
  change Seeker.Corner126.score (tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2
    (act make (atMake b m)).1.2)))) site ⟨0,0,2⟩) true true = 32
  rw [madeAtSource128]
  cases b <;> decide +kernel

theorem atPairHome128 (b : Bool) (m : Memory) :
    (atPair b m).1.2 site site = if b then (⟨-8,8,-8,-8⟩,⟨-8,8,-8,-8⟩)
      else (⟨-8,-8,8,-8⟩,⟨8,8,-8,8⟩) := by
  change tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2 (tickSecond 1
    (tickSecond 0 (tickSecond 2 (tickSecond 1 (tickSecond 0 (tickSecond 2
    (act make (atMake b m)).1.2)))))))))) site site = _
  rw [madeAtSource128]
  cases b <;> decide +kernel

theorem pairOpen128 (b : Bool) (m : Memory) : runs (writer site) (atPair b m) := by
  change gainPair false ((atPair b m).1.2 site site) ≠ zeroJ
  rw [atPairHome128]
  cases b <;> decide

theorem finishedField128 (b : Bool) (m : Memory) :
    (finished b m).1.2 = onlyAtJ site site
      (if b then (⟨0,0,-8,-8⟩,⟨-8,8,0,0⟩) else (⟨0,0,8,-8⟩,⟨8,8,0,0⟩)) := by
  change onlyAtJ site site (gainPair false ((atPair b m).1.2 site site)) = _
  rw [atPairHome128]
  cases b <;> rfl

theorem homeScore128 (b : Bool) (m : Memory) :
    Seeker.Corner126.score ((finished b m).1.2 site site) true (TubeJoint.ctxSideAt site 2) = 128 := by
  rw [finishedField128,onlyAtJ,if_pos ⟨rfl,rfl⟩]
  cases b <;> decide

end Seeker.Match128
