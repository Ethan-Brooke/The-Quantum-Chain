/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_TheMakingAsAHelperProgramXReadingsOnBothHelpersQuarterWordsOnBothTheirMeetingAndAQuarterWordOnTheSecondItsEndToldTheResource
title: The making as a helper program: x-readings on both helpers, quarter words on both, their meeting and a quarter
 word on the second, its end told the resource
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 15:20 Pacific: "OK, good proceed". This seat's making algebra (row 202:
 making_on_corners) and helper programs (APFSib.HelperProg). Pass 314: each branch of the x-reading leaves the first
 corner on branches 0, 1, 4 and 5 and the second on the rest. The quarter word's successes are its first sixteen
 branches (pass 297).
status: DEFINITIONS. Names only.
statement:
 1. cornerOf j: the corner an x-reading's branch j leaves: the first on branches 0, 1, 4 and 5, the second on the
    rest.
 2. resVec Fa Fb G ea eb r: on the helpers' corners, the resource a path makes from corners ea, eb: Fa on the first,
    Fb on the second, the meeting on record r, then G on the second.
 3. tailP: where the helpers meet, their meeting, then the quarter word on b; the end told the path's resource
    where the earlier quarter words and this one were successes (branches below sixteen), and nothing elsewhere.
 4. innerP: from two corners, the quarter word on a, then on b, then the tail.
 5. makeP: with instrument 1 the x-reading and instrument 2 the quarter word, the x-reading on helper a, then on
    helper b, then the middle from the corners they leave.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_HelperProgramsTreesOnTheHelpersWithAContinuationAtEachEndToldATagTheirActsMeetingsAndBindsAndTheirFormAtASituation

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld APFSib.HelperProg

namespace APFSib.MakeProg

/-- 1. The corner an x-reading's branch leaves: the first on branches 0, 1, 4 and 5, the second on the rest. -/
def cornerOf {n : ℕ} (j : Fin n) : Fin 2 → ℂ :=
  if j.val = 0 ∨ j.val = 1 ∨ j.val = 4 ∨ j.val = 5 then ![1, 0] else ![0, 1]

/-- 2. The resource a path makes from corners `ea`, `eb`: `Fa` on the first helper, `Fb` on the second, their meeting
on record `r`, then `G` on the second. -/
def resVec (Fa Fb G : Matrix (Fin 2) (Fin 2) ℂ) (ea eb : Fin 2 → ℂ) (r : Fin 2) : Fin 2 × Fin 2 → ℂ :=
  fun ab => ∑ y' : Fin 2, G ab.2 y' * ((if decide (ab.1 = y') = decide (r = 0) then 1 else 0) *
    ((Fa *ᵥ ea) ab.1 * (Fb *ᵥ eb) y'))

variable {S : Type}

/-- 3. The making's tail from where the helpers stand after their quarter words `Fa`, `Fb`: where they meet, their
meeting on record r, then the quarter word on b (branch j5); the end told `resVec Fa Fb G ea eb r` with `G` the map of
j5 where `ok` holds and j5 is a success (below sixteen), and nothing elsewhere. -/
noncomputable def tailP (sem : ∀ _ : S, Fin 4 → Inst S) (meets : S → S → Bool) (Fa Fb : Matrix (Fin 2) (Fin 2) ℂ)
    (ea eb : Fin 2 → ℂ) (ok : Bool) : HProg sem meets (Option (Fin 2 × Fin 2 → ℂ)) :=
  hmeet (fun _ r =>
    hact 3 (fun _ => 2) fun s6 j5 =>
      hret (if ok = true ∧ j5.val < 16 then some (resVec Fa Fb ((sem (s6 3) 2).K j5) ea eb r) else none)) none

/-- 4. The making's middle from corners `ea`, `eb`: the quarter word on a (branch j3), then on b (branch j4), then the
tail, with `ok` that both were successes. -/
noncomputable def innerP (sem : ∀ _ : S, Fin 4 → Inst S) (meets : S → S → Bool) (ea eb : Fin 2 → ℂ) :
    HProg sem meets (Option (Fin 2 × Fin 2 → ℂ)) :=
  hact 2 (fun _ => 2) fun s3 j3 =>
  hact 3 (fun _ => 2) fun s4 j4 =>
    tailP sem meets ((sem (s3 2) 2).K j3) ((sem (s4 3) 2).K j4) ea eb (decide (j3.val < 16 ∧ j4.val < 16))

/-- 5. The making: the x-reading (instrument 1) on helper a, then on helper b, then the middle from the corners
they leave. -/
noncomputable def makeP (sem : ∀ _ : S, Fin 4 → Inst S) (meets : S → S → Bool) :
    HProg sem meets (Option (Fin 2 × Fin 2 → ℂ)) :=
  hact 2 (fun _ => 1) fun _ j1 =>
  hact 3 (fun _ => 1) fun _ j2 =>
    innerP sem meets (cornerOf j1) (cornerOf j2)

end APFSib.MakeProg
