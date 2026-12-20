/-
APF Foundation Ledger — private research, Sib
name: APFSib_TwoFlatMembersTheirHeldMeetingTheSecondMembersTurnAndTheTurnedSettings
title: Two flat members, their held meeting, the second member's turn, and the turned settings
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author's word (10:28, "then let's find entanglement"; 11:15, "Do the work first"). The ruling of
 30 November 16:54: when two ways meet, at one place with one heading, the meeting is a hold of their joint, the parity
 quarter turn; it keeps no record and can be undone (`APFSib.HoldWorld.qturn2`, on file). The sums-of-pairs packet
 (Closet 50240d3, `APFSib.SumsOfPairs`).
status: definitions only.
statement: Supplied definitions.
 1. flat: a member of two rings with c = (1 + i)/2 on each ring (its two sides alike, as `qturn2_flat` on file has it).
 2. met: the joint c·c on the corners where the two members are on one side, c·c·i where they are on opposite sides.
 3. Vm = c·[[1, i], [i, 1]]: a turn of one member.
 4. C0 = Vm B0 Vm*, C1 = Vm B1 Vm*: the second member's settings turned by Vm. chshMet and mixChshMet: the CHSH score
    of a joint, and of a mixture of pairs, on Z, X (first member) and C0, C1 (second member).
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheMeetingHeldTheParityQuarterTurnOnTwoNumbersCornersAndTheWorldOfTwoCarriersAndTwoHelpersWhoseMeetingsAreHeldOrRead
import Definitions.Def_APFSib_TwoMembersOfTwoRingsJoinedByPairsAndSumsOfPairsTheTwoLitJointAndFourSettings

set_option autoImplicit false

namespace APFSib.HeldMeeting

open Matrix Complex APFSib.SumsOfPairs
open scoped Kronecker

/-- 1. A flat member: c on each ring. -/
noncomputable def flat : Fin 2 → ℂ := fun _ => c

/-- 2. The met joint: c·c where the two members are on one side, c·c·i where they are on opposite sides. -/
noncomputable def met : J → ℂ := fun p => c * c * (if p.1 = p.2 then 1 else I)

/-- 3. A turn of one member. -/
noncomputable def Vm : Matrix (Fin 2) (Fin 2) ℂ := c • !![1, I; I, 1]

/-- 4. The second member's settings, turned. -/
noncomputable def C0 : Matrix (Fin 2) (Fin 2) ℂ := Vm * B0 * Vmᴴ
noncomputable def C1 : Matrix (Fin 2) (Fin 2) ℂ := Vm * B1 * Vmᴴ

/-- 4. The CHSH score of a joint on the turned settings. -/
noncomputable def chshMet (v : J → ℂ) : ℝ :=
  (jread v (Zm ⊗ₖ C0) + jread v (Zm ⊗ₖ C1) + jread v (Xm ⊗ₖ C0) - jread v (Xm ⊗ₖ C1)).re

/-- 4. The CHSH score of a mixture of pairs on the turned settings. -/
noncomputable def mixChshMet {k : ℕ} (w : Fin k → ℝ) (xs ys : Fin k → Fin 2 → ℂ) : ℝ :=
  mixRead w xs ys (Zm ⊗ₖ C0) + mixRead w xs ys (Zm ⊗ₖ C1) + mixRead w xs ys (Xm ⊗ₖ C0)
    - mixRead w xs ys (Xm ⊗ₖ C1)

end APFSib.HeldMeeting
