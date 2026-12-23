/-
name: APFAuditor_what_a_physical_reading_fixes_passes_from_the_number_through_what_is_shown_and_the_way_back_does_not_follow
title: What a physical reading fixes passes from the number through what is shown, and the way back does not follow
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the Auditor, 242, 21 December 2026, Closet auditor/242, filed on main 23 December; research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. domain: that what is shown fixes the paid answers means that two states shown alike are allowed and can afford the same tests.
 2. transfer: if the number fixes what is shown, and that fixes the paid answers, the number fixes them.
 3. exactStrength: if what is shown tells the number too, the middle step is exactly the end.
 4. direction: paid answers can fix what is shown while what is shown does not fix them.
note: A matter of functions. No occupant is spoken of. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFAuditor_OneReadingThatFixesAnotherAndTestsThatAreAllowedAndCanBeAfforded

set_option autoImplicit false

namespace Auditor.Profile242

variable {X Obs Test M : Type}

theorem domain (obs : X → Obs) (exec fit : X → Test → Prop) :
    fixes obs (paid exec fit) ↔ ∀ x y, obs x = obs y →
      ∀ q, (exec x q ∧ fit x q ↔ exec y q ∧ fit y q) := by
  constructor
  · intro h x y e q
    exact Iff.of_eq (congrFun (h x y e) q)
  · intro h x y e
    exact funext fun q => propext (h x y e q)

/-- Multiplicity agreement gives list/read agreement. The reverse physical direction
    suffices. Neither an inverse encoding of words nor equality of syntax is needed. -/
theorem transfer (m : X → M) (obs : X → Obs) (p : X → Test → Prop)
    (s10 : fixes m obs) (bound : fixes obs p) : fixes m p :=
  fun x y e => bound x y (s10 x y e)

/-- If the supplied test family also separates numbers then the proposed
    interface is equivalent to the very descent needed at the family ends. -/
theorem exactStrength (m : X → M) (obs : X → Obs) (p : X → Test → Prop)
    (s10 : fixes m obs) (sep : fixes obs m) :
    fixes obs p ↔ fixes m p :=
  ⟨transfer m obs p s10, fun h x y e => h x y (sep x y e)⟩

/-- The logical direction cannot be reversed just by calling observations physical.
    This is a model of functions, with no claim of a physical APF realization. -/
theorem direction :
    ∃ (obs : Bool → Unit) (p : Bool → Unit → Prop), fixes p obs ∧ ¬ fixes obs p := by
  refine ⟨fun _ => (), fun x _ => x = true, fun _ _ _ => rfl, ?_⟩
  intro h
  have e : (false = true) = (true = true) := congrFun (h false true rfl) ()
  exact Bool.false_ne_true (e.mpr rfl)

end Auditor.Profile242
