/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 142
name: APFSeeker_TheNativeForLinkGeometryAndReceiverExecution
title: Native in the link geometry and receiver execution
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 142, Native142.lean and its original source and build records.
statement: Combine the actual native contributions of the two predecessors at a site.
-/
import Theorems.Thm_APFSeeker_the_trial_field_statements_for_signed_circuit_records

set_option autoImplicit false

namespace Seeker.Native142

open APFOne APFOne.Quarter APFPaper6.TwoWaysGrid APFPaper6.TwoWays

open APFPaper6.TurnRule3 APFPaper6.MarkGrid APFSib.Links

open APFOne.TicksBeforePair (site)

def seed (p : V3) : Joint2 :=
  if p = site then CornerScalar.joint Derivation.zeroGain singlet else zeroJ

/-- The second position stays at the receiver throughout a first-way flight. -/
def slice (v : V3 → Joint2) : JField := fun p q => if q = site then v p else zeroJ

/-- Combine the actual native contributions of the two predecessors at a site. -/
def combine (a b : ZMod 4) (J K : Joint2) : Joint2 :=
  let pair := fun u v => trueFrom (iPow a (APFPaper6.MarkWorld.relay u))
    (iPow b (APFPaper6.MarkWorld.relay v))
  swapJ (pair (swapJ J).1 (swapJ K).1, pair (swapJ J).2 (swapJ K).2)

def next (L : LinksQ) (i : Fin 3) (v : V3 → Joint2) (p : V3) : Joint2 :=
  combine (L i (behind i p)) (-L i p) (v (behind i p)) (v (ahead i p))

def axis (n : Nat) : Fin 3 := ⟨(n+1)%3, Nat.mod_lt _ (by decide)⟩

def value (L : LinksQ) : Nat → V3 → Joint2
  | 0 => seed
  | n+1 => next L (axis n) (value L n)

def state (n : Nat) (L : LinksQ) : JField := slice (value L n)

end Seeker.Native142
