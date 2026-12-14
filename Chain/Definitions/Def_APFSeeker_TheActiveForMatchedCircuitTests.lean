/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 151
name: APFSeeker_TheActiveForMatchedCircuitTests
title: Active in the matched circuit tests
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 151, Active151.lean and its original source and build records.
statement: Readings used on the left side of a proposed physical correspondence come from the reached B06 gate values, with one original serving history for all phases.
-/
import Theorems.Thm_APFSeeker_the_cycle_statements_for_matched_circuit_tests
import Theorems.Thm_APFSeeker_the_signed_sources_statements_for_matched_circuit_tests
import Theorems.Thm_APFSeeker_the_series_statements_for_modulator_identification

set_option autoImplicit false

open LawsOfForm

open Seeker.Interface149 (Phase eight)

open Seeker.Identify150 (Source switched reached eightWiring)

open Seeker.SignedSources151 (Code evalCode)

open Seeker.Hidden151 (changes)

namespace Seeker.Active151

/-- None is the common external input. Each other source is one specified gate. -/
def readSource {ι : Type*} (a : Bool) (s : ι → Bool) : Option ι → Bool
  | none => a
  | some j => s j

def place {ι : Type*} (labels : Fin 8 ↪ ι) : Source → Option ι :=
  Fin.cases none (fun i => some (labels i))

def act {ι : Type*} (W : ι → Option ι × Option ι) (a : Bool) (s : ι → Bool) (i : ι) : Bool :=
  nor2 (readSource a s (W i).1) (readSource a s (W i).2)

def ClosedWiring {ι : Type*} (W : ι → Option ι × Option ι) (labels : Fin 8 ↪ ι) : Prop :=
  ∀ i, let a := place labels (eightWiring i).1
       let b := place labels (eightWiring i).2
       W (labels i) = (a,b) ∨ W (labels i) = (b,a)

/-- Readings used on the left side of a proposed physical correspondence come
from the reached B06 gate values, with one original serving history for all phases. -/
def original (k : Fin 2) (s : Dispatch.Room) (p : Phase) (t : Fin 6) (i : Fin 8) : Bool :=
  value ((Trace150.cut k (Series150.stage k s p.val) t.val).2.2 (Timed150.j k i))

end Seeker.Active151
