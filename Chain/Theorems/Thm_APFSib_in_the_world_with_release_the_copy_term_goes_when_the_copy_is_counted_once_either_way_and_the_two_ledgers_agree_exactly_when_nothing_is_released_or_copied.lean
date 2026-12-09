/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvt, Sib, 2026-11-26; not gated, not reviewed)
name: APFSib_in_the_world_with_release_the_copy_term_goes_when_the_copy_is_counted_once_either_way_and_the_two_ledgers_agree_exactly_when_nothing_is_released_or_copied
title: In the builder's world with release: a making of a record already kept cannot be taken; the two ledgers agree exactly when nothing is released or copied; and the copy term goes, leaving twice the releases, if the copy is counted on both ledgers or on neither
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's word to this seat, 2026-11-26 18:58 Pacific: "See recent builder notes". A direction.
 No ruling. Set beside the builder's pass 217
 (Thm_APFMark_with_records_that_can_be_released_…, sha256 4627a688…) and the ruling of 2026-11-20 that a
 record a process keeps twice is paid for once.
status: Every statement is about the SUPPLIED world of
 Def_APFMark_AWorldWithATurnThatKeepsNoRecordAMakingAReleaseAndACopyBeyondReach. Nothing is derived from
 the inputs. No definition is added.
statement: in words.
 1. A making can be taken exactly where its record is not kept. So the world never keeps a record twice,
    and the ruling of 2026-11-20 is met by it for makings.
 2. Along every word that runs, the bill equals the rise of the holding ledger exactly when the word has no
    release and no copy.
 3. With the copies counted on the holding ledger as well (kept plus copied beyond reach), the bill is the
    rise of that ledger plus exactly twice the releases.
 4. With a copy billed nought (the bill less the copies), the bill is the rise of the holding ledger plus
    exactly twice the releases.
reading: the copy term in the builder's statement 6 is there because a copy is billed as a record and not
 counted as one held. Counted once either way, the two ledgers part by exactly twice the releases. Which
 way is right (a copy beyond reach as a new record, or as the same record kept again) is not chosen here.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that
 Born is derived.
-/
import Theorems.Thm_APFMark_with_records_that_can_be_released_the_turn_keeps_no_record_a_round_trip_bills_twice_its_makings_a_copied_record_is_never_released_and_the_two_ledgers_part_by_twice_the_releases

set_option autoImplicit false

namespace APFMark.Release

variable {R : Type} [DecidableEq R]

/-- 1. A making can be taken exactly where its record is not kept. -/
theorem a_making_can_be_taken_exactly_where_its_record_is_not_kept (x : St R) (r : R) :
    (step x (.make r)).isSome = true ↔ x.kept r = false := by
  cases h : x.kept r <;> simp [step, h]

/-- 2. The bill is the rise of the holding ledger exactly when nothing is released or copied. -/
theorem the_two_ledgers_agree_exactly_when_nothing_is_released_or_copied [Fintype R]
    (w : List (Move R)) (x y : St R) (hr : run x w = some y) :
    (billOf w : ℤ) = heldCount y - heldCount x ↔ nRelease w = 0 ∧ nCopy w = 0 := by
  have h := the_two_ledgers_part_by_twice_the_releases w x y hr
  constructor
  · intro e; omega
  · rintro ⟨a, b⟩; rw [h, a, b]; push_cast; linarith

/-- 3. With the copies on the holding ledger too, the two ledgers part by exactly twice the releases. -/
theorem with_the_copies_counted_as_held_the_two_ledgers_part_by_exactly_twice_the_releases [Fintype R]
    (w : List (Move R)) (x y : St R) (hr : run x w = some y) :
    (billOf w : ℤ) = (heldCount y + farCount y) - (heldCount x + farCount x) + 2 * nRelease w := by
  have h := the_two_ledgers_part_by_twice_the_releases w x y hr
  obtain ⟨_, hf⟩ := the_holding_ledger_rises_by_the_makings_less_the_releases w x y hr
  rw [h, hf]; linarith

/-- 4. With a copy billed nought, the two ledgers part by exactly twice the releases. -/
theorem with_the_copy_billed_nought_the_two_ledgers_part_by_exactly_twice_the_releases [Fintype R]
    (w : List (Move R)) (x y : St R) (hr : run x w = some y) :
    (billOf w : ℤ) - nCopy w = (heldCount y - heldCount x) + 2 * nRelease w := by
  have h := the_two_ledgers_part_by_twice_the_releases w x y hr
  rw [h]; linarith

end APFMark.Release
