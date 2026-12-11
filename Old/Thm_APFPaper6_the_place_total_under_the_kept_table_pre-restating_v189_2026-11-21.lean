/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-19; not gated, not reviewed)
name: APFPaper6_the_place_total_under_the_kept_table
title: With three directions the kept table reverses and triples the total of the six numbers at a place, whatever the pattern, and the table as first filed multiplies it by five; a pattern that totals nothing still totals nothing after either table
inputs_revision: 2026-11-18.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Def_APFPaper6_LongWavesKept3 (pass 68); Def_APFPaper6_LongWaves3 (pass 65, the total of a pattern);
 Def_APFPaper6_TurnRule3 (pass 61). The author's "Let’s keep pushing here" of 2026-11-19 12:18 HST.
consumes_inputs: none.
statement: (the_kept_table3_reverses_and_triples_the_place_total) for any pattern of six numbers, the
 total of the kept table on it is minus three times its total.
 (the_first_table3_multiplies_the_place_total_by_five) the total of the table of pass 61 on it is five
 times its total. (what_totals_nothing_still_totals_nothing_after_the_table) a pattern whose six numbers
 total nothing has a total of nothing after the kept table.
reading: at a place the table does to the total what it does to a long wave, for every pattern. So the
 total of the numbers at a place cannot tell, at that record, whether the pattern has anything in it but
 a long wave.
not_claimed: anything about the total after the hop that follows the table, where patterns at
 neighbouring places come together; that the patterns that total nothing are exactly the ones the kept
 table triples (by machine, kept to the planes; not typed).
-/
import Definitions.Def_APFPaper6_LongWavesKept3
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper6.TurnRule3

theorem the_kept_table3_reverses_and_triples_the_place_total (x : Headings6) :
    h6sum (tableStep3K x) = nscale (-3) (h6sum x) := by
  simp only [h6sum, tableStep3K, plus5, qmul, nadd, nscale]
  congr 1 <;> ring

theorem the_first_table3_multiplies_the_place_total_by_five (x : Headings6) :
    h6sum (tableStep3 x) = nscale 5 (h6sum x) := by
  simp only [h6sum, tableStep3, plus5, qmul, nadd, nscale]
  congr 1 <;> ring

theorem what_totals_nothing_still_totals_nothing_after_the_table (x : Headings6)
    (hx : h6sum x = ⟨0, 0, 0, 0⟩) : h6sum (tableStep3K x) = ⟨0, 0, 0, 0⟩ := by
  rw [the_kept_table3_reverses_and_triples_the_place_total, hx]
  simp [nscale]

end APFPaper6.TurnRule3
