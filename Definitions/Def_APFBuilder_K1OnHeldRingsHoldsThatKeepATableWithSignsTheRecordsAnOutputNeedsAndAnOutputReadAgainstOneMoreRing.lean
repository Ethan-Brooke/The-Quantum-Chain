/-
APF Foundation Ledger, research row (session EthanBrooke-01WrrBvu, the builder, 2026-12-21; not gated, not reviewed)
name: APFBuilder_K1OnHeldRingsHoldsThatKeepATableWithSignsTheRecordsAnOutputNeedsAndAnOutputReadAgainstOneMoreRing
title: K1 on held rings: holds that keep a table with signs, the records an output needs, and an output read against one more ring
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-12-21 15:28 Pacific: "Next let's finish k1". Paper 5 Supplement v7.33, lines 339 to 394 and
 3038 to 3041. Rows 906, 908, 1031 and 391; the proposed form of B06 with the bill on processes; ruling B; records
 109 (call 1), 110 (call 11), 112 (call 16), 144, 153, 168 and 193.
status: DEFINITIONS. Not a ruling.
statement: in words. Definitions only: what it is for a hold to keep a table with signs; the knock on one ring and the
 heading turn of two, on the outputs; ruling B's keeping rule on the outputs; the records an output needs when it alone
 is drawn; an output read against one more ring of the same context.
note: definitions only.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSib_TheOutputsOfAContextOfNHeldRingsARearrangementTheCommonKnockARingPermutationWithEachRingKnockedAndTheRingsPhases
import Definitions.Def_APFPaper5_K1_SourcePartyScore
import Definitions.Def_APFSib_TheHeadingTurnOfTwoRingsOfAContextAndTheRealAlgebraTheRingKnocksAndHeadingTurnsGenerate

set_option autoImplicit false

namespace APFBuilder.K1OnHeldRings

open APFPaper5.K1 APFSib.MobiusOccupant.ContextHoldReach

variable {n : ℕ}

/-- An output turned over counts with its sign (record 110, call 11). -/
def sg (b : Bool) : ℝ := if b then -1 else 1

/-- A rearrangement of the outputs, each turned over or not, keeps a table with signs. -/
def KeepsSigned (G : Fin n × Bool → Fin n × Bool → ℝ) (π : Equiv.Perm (Fin n × Bool))
    (s : Fin n × Bool → Bool) : Prop :=
  ∀ i j, sg (s i) * sg (s j) * G (π i) (π j) = G i j

/-- The knock on ring `r` alone: its first output reads the second turned over, its second the first. -/
def knockPerm (r : Fin n) : Equiv.Perm (Fin n × Bool) where
  toFun p := if p.1 = r then (p.1, !p.2) else p
  invFun p := if p.1 = r then (p.1, !p.2) else p
  left_inv p := by obtain ⟨a, x⟩ := p; by_cases h : a = r <;> simp [h]
  right_inv p := by obtain ⟨a, x⟩ := p; by_cases h : a = r <;> simp [h]

def knockSign (r : Fin n) (p : Fin n × Bool) : Bool := decide (p.1 = r) && !p.2

/-- The heading turn of rings `j` and `k` (record 168): ring `k`'s outputs, turned over, go to ring `j`, and ring `j`'s
go to ring `k`. -/
def turnPerm (j k : Fin n) : Equiv.Perm (Fin n × Bool) := (Equiv.swap j k).prodCongr (Equiv.refl Bool)

def turnSign (j : Fin n) (p : Fin n × Bool) : Bool := decide (p.1 = j)

/-- What record 110 (call 11) with records 144 and 168 says of a table: the knock on each ring alone and the heading
turn of each two rings keep it with signs. -/
def HoldsKeep (G : Fin n × Bool → Fin n × Bool → ℝ) : Prop :=
  (∀ r, KeepsSigned G (knockPerm r) (knockSign r)) ∧
    ∀ j k, j ≠ k → KeepsSigned G (turnPerm j k) (turnSign j)

variable {Dn Pr R : Type*} [DecidableEq Dn]

/-- Ruling B's keeping rule on the outputs, on a finite set of records. -/
noncomputable def outKeeps (M : Pr → Set R) (A : Pr → Set R → Dn → Prop) (V : Pr → Dn → Set R → Prop)
    (out : Fin n × Bool → Dn) (K : Finset R) (T : Finset (Fin n × Bool)) (r : ↥K) : Bool :=
  sourceKeeps M A V out T r.val

/-- The records an output needs when it alone is drawn. -/
noncomputable def aloneMark (M : Pr → Set R) (A : Pr → Set R → Dn → Prop) (V : Pr → Dn → Set R → Prop)
    (out : Fin n × Bool → Dn) (K : Finset R) (o : Fin n × Bool) (r : ↥K) : Bool :=
  outKeeps M A V out K {o} r

/-- Ring's marks `(x, y)` read against a ring with marks `(a, b)`: turned back by as many knocks as `(a, b)` is on. -/
def against : Bool → Bool → Bool → Bool → Bool × Bool
  | false, false, x, y => (x, y)
  | true, false, x, y => (y, !x)
  | true, true, x, y => (!x, !y)
  | false, true, x, y => (!y, x)

/-- The outputs of rings 1 to `n` of a context of `n + 1` held rings, read against ring 0. -/
def readAgainst (o : Outs (n + 1)) : Outs n := fun p =>
  let q := against (o (0, false)) (o (0, true)) (o (p.1.succ, false)) (o (p.1.succ, true))
  if p.2 then q.2 else q.1

end APFBuilder.K1OnHeldRings
