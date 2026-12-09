/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_TheCNOTTreeOfTheWorldOfTwoPairsWithMeetingsTwoMeetingsTurnsAReadingOfTheHelperItsReturnAndTheSteeredCorrectionsAsSlots
title: The CNOT tree of the world of two pairs with meetings: two meetings, the turns, a reading of the helper, its
 return, and the steered corrections, each turn, return and correction a slot
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The builder's MSG_283 (09:00), asking this seat for the CNOT tree with each turn, correction and return as
 a slot, a family of trees one per situation. This seat's meeting world (APFSib.MeetWorld, row 181) and its meeting
 identities (APFSib.Meeting, row 180). The author's word of 2026-11-30 08:00 (RULING of 08:01) and 06:42 (RULING of
 06:45).
status: DEFINITIONS. A tree built from slots; what the slots are is left to whoever fills them.
statement:
 1. graft8: a process tree with a tree from each situation set at each of its ends. leafEnd8: where a leaf ends.
 2. meet01, meet12: the meeting of the first carrier and the helper, and of the helper and the second carrier.
 3. cnotTree: from s0, a meeting of 0 and 1; the turns of 1 and of 2; a meeting of 1 and 2; the turns of 1 and of 2
    again; a turn of the helper toward the reading's axis; the reading of the helper; its return; a correction on 0
    where the second meeting's record is the second; a correction on 2 where the first meeting's record and the side
    read disagree.
note: The slots are turn (one per number and situation), pre (the turn of the helper toward the reading's axis), ret
 (the helper's return after each branch of the reading), and flipZ, flipX (the corrections). The reading itself, rd,
 is one act at each situation, and rdSide is the side each of its branches reads. No lane. No claim that the transfer is forced, that the carrier gap is closed or
 narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheWorldOfTwoPairsWithMeetingsThreeNumbersAndAFreeWayTheirInstrumentsProcessTreesAndTheirActOnTheCarriersWithTheHelperPreparedAndForgotten

set_option autoImplicit false

open APFSib.Fragment APFSib.MeetWorld

namespace APFSib.MeetCNOT

/-- 1. A process tree with a tree from each situation set at each of its ends. -/
def graft8 {J : Type} {B : J → Type} {isem : ∀ s, B s → Inst8 J} :
    {s : J} → Tree8 B isem s → (∀ s', Tree8 B isem s') → Tree8 B isem s
  | _, .done s, k => k s
  | _, .step s b child, k => .step s b (fun j => graft8 (child j) k)

variable {S : Type} {A : S → Type}

/-- 1. The situation at which a process tree's leaf ends. -/
def leafEnd8 {J : Type} {B : J → Type} {isem : ∀ s, B s → Inst8 J} :
    {s : J} → (t : Tree8 B isem s) → Fin (leafN8 t) → J
  | _, .done s => fun _ => s
  | _, .step _ _ child => fun l =>
      leafEnd8 (child ((finSigmaFinEquiv (n := fun j => leafN8 (child j))).symm l).1)
        ((finSigmaFinEquiv (n := fun j => leafN8 (child j))).symm l).2

/-- 2. The meeting of the first carrier and the helper. -/
def meet01 (s : Fin 3 → S) : JAct A s := .inr ⟨(0, 1), by decide⟩

/-- 2. The meeting of the helper and the second carrier. -/
def meet12 (s : Fin 3 → S) : JAct A s := .inr ⟨(1, 2), by decide⟩

/-- 3. The CNOT tree from `s0`. The first meeting's record is `k1`, the second's `k2`, and the reading's branch `j`,
which reads the helper's side `rdSide s5 j`. Before the reading, `pre` turns the helper toward the axis the reading
reads, chosen where the turns leave it. -/
noncomputable def cnotTree (sem : ∀ s, A s → Inst S)
    (turn : Fin 3 → ∀ s, Tree8 (JAct A) (jsem sem) s) (pre : ∀ s, Tree8 (JAct A) (jsem sem) s)
    (rd : ∀ s, JAct A s) (rdSide : ∀ s, Fin (jsem sem s (rd s)).n → Fin 2)
    (ret : ∀ s (j : Fin (jsem sem s (rd s)).n), Tree8 (JAct A) (jsem sem) ((jsem sem s (rd s)).next j))
    (flipZ flipX : ∀ s, Tree8 (JAct A) (jsem sem) s) (s0 : Fin 3 → S) : Tree8 (JAct A) (jsem sem) s0 :=
  .step s0 (meet01 s0) (fun (k1 : Fin 2) =>
    graft8 (turn 1 s0) (fun s1 => graft8 (turn 2 s1) (fun s2 =>
      .step s2 (meet12 s2) (fun (k2 : Fin 2) =>
        graft8 (turn 1 s2) (fun s3 => graft8 (turn 2 s3) (fun s4 => graft8 (pre s4) (fun s5 =>
          .step s5 (rd s5) (fun j =>
            graft8 (ret s5 j) (fun s6 =>
              graft8 (if k2 = 0 then .done s6 else flipZ s6) (fun s7 =>
                if decide (k1 = 0) = decide (rdSide s5 j = 0) then .done s7 else flipX s7))))))))))

end APFSib.MeetCNOT
