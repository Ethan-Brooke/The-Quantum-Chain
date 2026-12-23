/-
name: APFAuditor_a_reading_of_n_active_held_rings_into_n_rings_that_turns_with_each_of_them_is_not_blind_to_the_common_knock
title: A reading of n active held rings into n rings that turns with each of them is not blind to the common knock
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 249, Closet branch auditor/249-4a09504a, 21 December 2026, private research; carried on her yes of Auditor
 250 and record 196. Imports are pointed at the rows on the tree. The reserved bound name is renamed Uses. No statement
 is changed.
status: PROVED (standard axioms).
statement: in words.
 1. Turning one more ring is the knock on that ring, after the others are turned.
 2. A reading of n held rings into n rings that turns with the knock on each ring turns with the common knock.
 3. So on a nonempty context no reading of all n rings, active on each, ignores the common knock.
note: It answers a reading of row 3760 that would count n rings where only n - 1 can be read. No spare ring follows (P5
 gives none). These are output maps, not claims that such a reading or protocol exists. K1 stays open.
No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFAuditor_TheHeldRingsOfAContextTurnedOnAChosenSetOfRingsOnly

set_option autoImplicit false

namespace Auditor249
open APFBuilder.K1OnHeldRings APFSib.MobiusOccupant.ContextHoldReach
variable {n : ℕ}

theorem insertTurn (S : Finset (Fin n)) (r : Fin n) (hr : r ∉ S) (o : Outs n) :
    partialTurn (insert r S) o =
    rearr (knockPerm r) (knockSign r) (partialTurn S o) := by
  funext p
  obtain ⟨i,b⟩ := p
  by_cases hi : i = r
  · subst i
    cases b <;> simp [partialTurn, cknock, rearr, knockPerm, knockSign, hr]
  · cases b <;> simp [partialTurn, cknock, rearr, knockPerm, knockSign, hi]

theorem allActive (f : Outs n → Outs n)
    (h : ∀ r o, f (rearr (knockPerm r) (knockSign r) o) =
      rearr (knockPerm r) (knockSign r) (f o)) (o : Outs n) :
    f (cknock o) = cknock (f o) := by
  have step : ∀ S : Finset (Fin n), f (partialTurn S o) = partialTurn S (f o) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have e : ∀ x : Outs n, partialTurn ∅ x = x := by
        intro x
        funext p
        simp [partialTurn]
      rw [e, e]
    | @insert r S hr ih =>
      rw [insertTurn S r hr, insertTurn S r hr, h, ih]
  have u : ∀ x : Outs n, partialTurn Finset.univ x = cknock x := by
    intro x
    funext p
    simp [partialTurn]
  simpa only [u] using step Finset.univ

/-- On any nonempty context the same n active rings cannot carry all n
    knock actions on an n-ring output readout that ignores their common knock. -/
theorem noFullRead (r : Fin n) (f : Outs n → Outs n)
    (quiet : ∀ o, f (cknock o) = f o)
    (active : ∀ i o, f (rearr (knockPerm i) (knockSign i) o) =
      rearr (knockPerm i) (knockSign i) (f o)) : False := by
  let o : Outs n := fun _ => false
  have fixed : cknock (f o) = f o := (allActive f active o).symm.trans (quiet o)
  have bad := two_common_knocks_turn_every_output_over (f o) (r, false)
  rw [fixed, fixed] at bad
  cases h : f o (r, false) <;> simp [h] at bad

end Auditor249
