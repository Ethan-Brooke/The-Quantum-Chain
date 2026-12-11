/-
APF Foundation Ledger — definition node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-14; not gated, not reviewed)
name: APFB02_DomainComplete
title: The reading "the state can go on to do this", what it is for the listed distinctions to settle a reading, and what it is for the list to be complete
inputs_revision: 2026-11-14.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author, 2026-11-14 17:35 HST: "Told apart is in the def of continuation profile"
 (RULING_told_apart_in_the_definition_2026-11-14). Paper 1 Supplement v9.28: 1224-1235 (the class of finite
 admissible continuations available from a raw possibility; "Membership ... is certified in finite
 experiments by executing the continuation"), 1247-1257 (continuation identity is equality of that class),
 1745-1750 (a physical distinction is a quotient-descending separator with a finite admissible enforcement
 protocol). FOUNDATION_INPUTS.json revision 2026-11-14.1, B01 and B02 (first sentence), and the scope in
 B02's amendment block (each distinction counted once; a reading made from distinctions is not claimed to
 be a member of the domain).
standing: three predicates, typed by this seat to state the author's remark exactly. They state no input.
 DomainComplete is not an adopted reading; whether a context's list of distinctions is complete by
 definition is the author's to say.
statement: admits Cont q is the two-valued reading that is true exactly at the states whose continuation
 profile holds q. Settles reads r says states that the listed distinctions read alike are read alike by r.
 DomainComplete Cont reads says every two-valued reading that separates only continuation profiles is
 settled by the listed distinctions.
-/
import Definitions.Def_APFB02_ToldApart

set_option autoImplicit false
namespace APFB02

/-- The reading "the state can go on to do `q`". -/
noncomputable def admits {X Q : Type*} (Cont : X → Q → Prop) : Q → X → Bool :=
  fun q x => @decide (Cont x q) (Classical.propDecidable _)

/-- The listed distinctions settle a reading: states they read alike are read alike by it. -/
def Settles {X D : Type*} (reads : D → X → Bool) (r : X → Bool) : Prop :=
  ∀ x y : X, (∀ d : D, reads d x = reads d y) → r x = r y

/-- The list of distinctions is complete: every two-valued reading that separates only continuation
profiles is settled by the listed distinctions. -/
def DomainComplete {X Q D : Type*} (Cont : X → Q → Prop) (reads : D → X → Bool) : Prop :=
  ∀ r : X → Bool, (∀ x y : X, Cont x = Cont y → r x = r y) → Settles reads r

end APFB02
