/-
APF Foundation Ledger — private research, Seeker 190
name: APFSeeker_thirteen_input_steps_select_the_original_sign_drawing
title: Thirteen input steps select E4 among the named mirrored candidates
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: The ordinary row lists, mirrored drawing and return test of Seeker 190.
statement: On these candidate rows the first sign is positive after the input word exactly for E4.
-/
import Definitions.Def_APFSeeker_TheOrdinaryTransitionsAndAnInputOnlyTestOfTheDisturbedSign

set_option autoImplicit false

namespace Seeker.Source190

open APFSib.EightMarks (e4Net)

theorem single (a b d : Row) (ha : a ∈ possible 0) (hb : b ∈ possible 1)
    (hd : d ∈ possible 6) :
    predict (drawing a b d) returnTest 3 = true ↔ drawing a b d = e4Net := by
  simp [possible] at ha hb hd
  rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

end Seeker.Source190
