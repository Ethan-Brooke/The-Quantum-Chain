/-
name: APFAuditor_OneReadingThatFixesAnotherAndTestsThatAreAllowedAndCanBeAfforded
title: One reading that fixes another, and tests that are allowed and can be afforded
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 242, 21 December 2026, Closet auditor/242, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: definitions only.
statement: in words.
 fixes: states alike in the one are alike in the other. paid: a test that runs and fits.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/


set_option autoImplicit false

namespace Auditor.Profile242

variable {X Obs Test M : Type}

def fixes (f : X → M) (g : X → Obs) := ∀ x y, f x = f y → g x = g y

/-- The physical test index is fixed across the comparison and includes blocked offers. -/
def paid (exec fit : X → Test → Prop) (x : X) (q : Test) := exec x q ∧ fit x q

end Auditor.Profile242
