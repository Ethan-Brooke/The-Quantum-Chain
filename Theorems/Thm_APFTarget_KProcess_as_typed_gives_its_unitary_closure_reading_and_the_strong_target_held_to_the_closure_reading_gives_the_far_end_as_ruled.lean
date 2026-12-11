/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-28; not gated, not reviewed)
name: APFTarget_KProcess_as_typed_gives_its_unitary_closure_reading_and_the_strong_target_held_to_the_closure_reading_gives_the_far_end_as_ruled
title: KProcess as row 104 types it gives its unitary closure reading, and the strong target held to the closure reading gives the far end as ruled
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: CONSULTED FIRST. The author, 2026-11-28 16:22 Pacific: "KProcess is read as the unitary closure: every
 unitary is approached by the action of a returning list." The definition file typed beside this one; row 107's
 StrongTargetClosure.
status: About the target only. Nothing here is a world, and nothing here is derived.
statement: in words.
 1. Every matrix is nearer than every positive ε to itself.
 2. KProcess gives KProcessUnitary: a unitary is a Kraus family of one operator summing to one, so KProcess gives a
    process acting as it exactly, hence nearer than every positive ε.
 3. So the strong target held to the closure reading (row 107) gives the far end as ruled.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived. No claim that K1 to K5, or any of their clauses, is discharged. The ruled reading is weaker than
 KProcess as typed, which row 114 shows fails for the bridge's representation; whether the ruled reading holds for
 it is open.
-/
import Definitions.Def_APFTarget_KProcessReadAsTheUnitaryClosureAndTheFarEndAsRuled

set_option autoImplicit false

namespace APFTarget

theorem near_self {a b : Type} (ε : ℝ) (hε : 0 < ε) (A : Matrix a b ℂ) : Near ε A A := by
  intro i j
  simp [hε]

theorem KProcess_gives_KProcessUnitary {F : Fragment} (R : SoundRep F) (P : Processes F)
    (h : KProcess R P) : KProcessUnitary R P := by
  intro Q hQ ε hε
  obtain ⟨p, hp⟩ := h 1 (fun _ => Q) (by simpa using hQ)
  refine ⟨p, fun s => ?_⟩
  rw [hp s]
  simpa using near_self ε hε (Q * R.ρ s * ct Q)

theorem the_strong_target_held_to_the_closure_reading_gives_the_far_end_as_ruled (F : Fragment) (P : Processes F)
    (h : StrongTargetClosure F P) : StrongTargetAsRuled F P := by
  obtain ⟨R, h1, h2, h3⟩ := h
  exact ⟨R, h1, h2, KProcess_gives_KProcessUnitary R P h3⟩

end APFTarget
