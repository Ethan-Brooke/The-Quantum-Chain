/-
APF Foundation Ledger — DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-30; not gated, not reviewed)
name: APFSib_HelperProgramsTreesOnTheHelpersWithAContinuationAtEachEndToldATagTheirActsMeetingsAndBindsAndTheirFormAtASituation
title: Helper programs: trees on the helpers with a continuation at each end, told a tag; their acts, meetings and
 binds; and their form at a situation
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The author, 2026-11-30 15:05 Pacific: "Proceed". This seat's row 198 (prep as a tree with a continuation told
 a tag at each end) and its NOTE of 14:58 (the making's tree is next). The world of two carriers and two helpers
 (row 181: JAct4, jsem4) and process trees (TreeM, leafNM, leafKM, leafEndM).
status: DEFINITIONS. Names only.
statement:
 1. HProg T: a program on the four numbers which, given a tree to set at each end with its tag of type T, gives a tree
    from every situation.
 2. hret t: nothing done, the end told t.
 3. hact i a cont: the act a on number i, then the program cont for its branch.
 4. hmeet cont fail: where the two helpers' situations meet, their meeting, then cont for its record; elsewhere
    nothing done, the end told fail.
 5. hbind P Q: P, then at each of its ends Q of the tag it was told.
 6. PFormAt P s ι tag endS K: from s, P's leaves are, path by path p of ι, those of what is set at endS p with tag
    tag p, after the map 1 ⊗ K p on the four numbers: every sum over the leaves is so split, and every leaf so made.
note: Version of 15:56: the second tag type of hbind is named T' (it was named by a bare capital letter the gate
 forbids); nothing else changed. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is
 derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheWorldOfTwoCarriersAndTwoHelpersWithMeetingsOfferedOnlyWhereTwoNumbersMeetAndTheCZResourceTree

set_option autoImplicit false

open Matrix APFSib.MTree APFSib.CZResource APFSib.Fragment APFSib.ResWorld

namespace APFSib.HelperProg

variable {S : Type} {A : S → Type}

/-- 1. A program on the four numbers with ends told a tag of type `T`. -/
abbrev HProg (sem : ∀ s, A s → Inst S) (meets : S → S → Bool) (T : Type) : Type :=
  (T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s

/-- 2. Nothing done; the end told `t`. -/
def hret {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (t : T) : HProg sem meets T :=
  fun k s => k t s

/-- 3. The act `a s` on number `i`, then `cont` for its branch. -/
noncomputable def hact {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (i : Fin 4) (a : ∀ s : Fin 4 → S, A (s i))
    (cont : ∀ (s : Fin 4 → S), Fin (sem (s i) (a s)).n → HProg sem meets T) : HProg sem meets T :=
  fun k s => .step s (.inl ⟨i, a s⟩) (fun j => cont s j k _)

/-- 4. Where the helpers' situations meet, their meeting, then `cont` for its record; elsewhere nothing done, the
end told `fail`. -/
noncomputable def hmeet {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (cont : (Fin 4 → S) → Fin 2 → HProg sem meets T)
    (fail : T) : HProg sem meets T :=
  fun k s => if h : meets (s 2) (s 3) = true then
      .step s (.inr ⟨(2, 3), by decide, h⟩) (fun r => cont s r k _)
    else k fail s

/-- 5. `P`, then at each of its ends `Q` of the tag it was told. -/
def hbind {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T T' : Type} (P : HProg sem meets T)
    (Q : T → HProg sem meets T') : HProg sem meets T' :=
  fun k s => P (fun t s' => Q t k s') s

/-- 6. From `s`, the leaves of `P` are, path by path, those of what is set at the path's end with its tag, after the
map 1 ⊗ K on the four numbers. -/
def PFormAt {sem : ∀ s, A s → Inst S} {meets : S → S → Bool} {T : Type} (P : HProg sem meets T) (s : Fin 4 → S)
    (ι : Type) [Fintype ι] (tag : ι → T) (endS : ι → Fin 4 → S)
    (K : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Prop :=
  (∀ (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (Φ : Matrix W4 W4 ℂ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
    ∑ l, Φ (leafKM (P k s) l) =
      ∑ p, ∑ l' : Fin (leafNM (k (tag p) (endS p))),
        Φ (leafKM (k (tag p) (endS p)) l' * APFTarget.kron (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (K p))) ∧
  (∀ (k : T → ∀ s, TreeM (JAct4 A meets) (jsem4 sem meets) s) (l : Fin (leafNM (P k s))),
    ∃ (p : ι) (l' : Fin (leafNM (k (tag p) (endS p)))),
      leafKM (P k s) l = leafKM (k (tag p) (endS p)) l' *
        APFTarget.kron (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (K p) ∧
      leafEndM (P k s) l = leafEndM (k (tag p) (endS p)) l')

end APFSib.HelperProg
