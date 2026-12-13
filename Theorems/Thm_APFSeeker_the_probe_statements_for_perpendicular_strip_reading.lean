/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 148
name: APFSeeker_the_probe_statements_for_perpendicular_strip_reading
title: Probe in the perpendicular strip reading
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 148, Probe148.lean and its original source and build records.
statement: The three paths to the lower side contribute an odd number of four-unit terms even in arbitrary link phases. This is the native guard on the eight-tick cut.
-/
import Definitions.Def_APFSeeker_TheProbeForPerpendicularStripReading

set_option autoImplicit false

namespace Seeker.Probe148

open APFOne.Quarter APFPaper6.TurnRule3 APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFPaper6.MarkGrid APFSib.Links Seeker.Native142

open APFOne.TicksBeforePair (site)

private theorem choices : ∀ j : ZMod 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide

private theorem pow1 (q : Num4) : iPow 1 q = iTurn q := rfl

private theorem pow2 (q : Num4) : iPow 2 q = iTurn (iTurn q) := rfl

private theorem pow3 (q : Num4) : iPow 3 q = iTurn (iTurn (iTurn q)) := rfl

private theorem upperCount (j : Joint2) (i : ZMod 4) (u v : ℤ) (hc : counts j u v) :
    let q := iPow i (APFPaper6.MarkWorld.relay (swapJ j).1)
    pairCount q.r q.x (u+v) := by
  rcases hc with ⟨⟨h1,h2,hu⟩,⟨h3,h4,hv⟩⟩
  rcases choices i with rfl|rfl|rfl|rfl <;>
    norm_num [iPow_zero,pow1,pow2,pow3,iTurn,turnInPlace,qmul,APFPaper6.MarkWorld.relay,
      swapJ,pairCount] <;> omega

private theorem lowerCount (j : Joint2) (i : ZMod 4) (u v : ℤ) (hc : counts j u v) :
    let q := iPow i (APFPaper6.MarkWorld.relay (swapJ j).1)
    pairCount q.y q.z (u+v) := by
  rcases hc with ⟨⟨h1,h2,hu⟩,⟨h3,h4,hv⟩⟩
  rcases choices i with rfl|rfl|rfl|rfl <;>
    norm_num [iPow_zero,pow1,pow2,pow3,iTurn,turnInPlace,qmul,APFPaper6.MarkWorld.relay,
      swapJ,pairCount] <;> omega

private theorem incoming (L : LinksQ) (n : Nat) (p : V3) :
    counts (value L n p) (pathCounts n p).1 (pathCounts n p).2 := by
  induction n generalizing p with
  | zero =>
    by_cases hp : p = site
    · subst p
      change counts (seed site) (pathCounts 0 site).1 (pathCounts 0 site).2
      unfold counts pairCount
      decide +kernel
    · simp [value,seed,pathCounts,hp,counts,pairCount,zeroJ]
  | succ n ih =>
    exact ⟨upperCount _ _ _ _ (ih (behind (axis n) p)),
           lowerCount _ _ _ _ (ih (ahead (axis n) p))⟩

/-- The three paths to the lower side contribute an odd number of four-unit
terms even in arbitrary link phases. This is the native guard on the eight-tick cut. -/
theorem openPickup (L : LinksQ) :
    openFirstAt ⟨2,1,-3⟩ false (state 8 L) := by
  rw [openIff]
  change (value L 8 ⟨2,1,-3⟩).2 ≠ _
  intro dark
  have parity := (incoming L 8 ⟨2,1,-3⟩).2.2.2
  rw [dark] at parity
  have count : (pathCounts 8 ⟨2,1,-3⟩).2 = 12 := by decide +kernel
  rw [count] at parity
  norm_num at parity

end Seeker.Probe148
