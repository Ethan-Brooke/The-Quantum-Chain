/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-12; not gated, not reviewed)
name: APFPaper5_K1_SharedCount
title: The score of two held families as their shared distinctions, each counted once
inputs_revision: 2026-10-04.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Author's remark of 2026-11-12, "Numbers are a count of distinctions".
standing: ADOPTED by the author on 2026-11-12 ("1and2 are adopted") as the K layer's score on the record-book
 side. It is a definition of a score from ledger objects: a choice, not a consequence of any input. Off the
 record-book side the identification of a score stays deferred (ruling 4 of the eight decisions).
statement: sharedTable fam i j is the atom table whose atoms are the distinctions, each with weight 1, and in
 which family i marks exactly the distinctions it holds. Read: the number of distinctions that families i and
 j both hold. The equality with the cardinality of the intersection is Thm_APFPaper5_K1_shared_count_card.
-/
import Definitions.Def_APFPaper5_K1_MarkTable

set_option autoImplicit false
namespace APFPaper5.K1

universe u v
variable {ι : Type u} {D : Type v} [Fintype D] [DecidableEq D]

/-- Unit weight on every distinction; family `i` marks the distinctions it holds. -/
def sharedTable (fam : ι → Finset D) : ι → ι → ℝ :=
  atomTable (fun _ : D => (1 : ℝ)) (fun i d => decide (d ∈ fam i))

end APFPaper5.K1
