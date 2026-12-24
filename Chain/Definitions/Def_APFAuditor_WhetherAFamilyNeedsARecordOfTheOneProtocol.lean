/-
name: APFAuditor_WhetherAFamilyNeedsARecordOfTheOneProtocol
title: Whether a family needs a record of the one protocol
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 246, 21 December 2026, Closet auditor/246, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. A bound letter is renamed, as the gate asks. No statement is changed.
status: definitions only.
statement: in words.
 responses: whether some of the members need a given kept record.
note: Definitions of the research file named in the source line, unchanged. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFPaper1_DrawsExactly
import Theorems.Thm_APFPaper5_K1_source_party_score_meets_K1

set_option autoImplicit false

open APFPaper1.Source APFPaper5.K1

namespace Auditor246

variable {D P R : Type*} [DecidableEq D] {M : P → Set R}
  {A : P → Set R → D → Prop} {Us : P → D → Set R → Prop}
  {test : D → Prop} {S : Finset D} {p : P}

noncomputable def responses (M : P → Set R) (A : P → Set R → D → Prop) (Us : P → D → Set R → Prop)
    (S : Finset D) (K : Finset R) (T : Finset ↥S) (r : ↥K) : Bool :=
  sourceKeeps M A Us (fun i : ↥S => i.val) T r.val

end Auditor246
