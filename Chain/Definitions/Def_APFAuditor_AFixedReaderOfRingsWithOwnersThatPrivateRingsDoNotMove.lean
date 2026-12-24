/-
name: APFAuditor_AFixedReaderOfRingsWithOwnersThatPrivateRingsDoNotMove
title: A fixed reader of rings with owners that private rings do not move
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Auditor 301 (Closet auditor/301), 23 December 2026, 14:02, her answer to Sib 671 and 672. Research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 Defined here: Bank. Calibrated on one way to each pair of stands.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_TheFourSettingsOfTwoAndTheTwoSignedComparisons
import Theorems.Thm_APFAuditor_With_both_family_laws_a_reading_by_owned_rings_exists_exactly_when_two_signed_comparisons_hold_and_owners_alone_let_the_mirror_in_if_private_rings_are_read_together

set_option autoImplicit false

namespace APFAuditor.Read301

open APFAuditor.Tests301 APFAuditor.Paths300 APFSib.WhoseRing APFSib.TheCalculussRing

open APFSib.PutTogether APFSib.Proposition APFSib.ThisIsAdditivity

variable {V W G : Type}

/-- With this particular assignment, a fixed decoder may combine the shared and
stationary rings in any manner. Sensitivity to singly owned inputs is tested
only on reached states. Calibrate on one route for each endpoint. -/
structure Bank (n : ℕ) (E : Stand → Stand → G) where
  a : Fin n → Bool
  b : Fin n → Bool
  z : Fin n → Hist → Stand
  fixed : ∀ i, Whose (a i) (b i) (z i)
  read : (Fin n → Stand) → G
  path : Stand → Stand → Hist
  reaches : ∀ x y, pos (path x y) = (x,y)
  calibrate : ∀ x y, read (fun i => z i (path x y)) = E x y
  access : ∀ h t, (∀ i, a i = b i → z i h = z i t) →
    read (fun i => z i h) = read (fun i => z i t)

variable {n : ℕ} {E : Stand → Stand → G}

variable [AddCommGroup G]

end APFAuditor.Read301
