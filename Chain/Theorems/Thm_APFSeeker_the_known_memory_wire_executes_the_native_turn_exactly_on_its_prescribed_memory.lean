/-
APF Foundation Ledger — theorem candidate, 2026-12-10
name: APFSeeker_the_known_memory_wire_executes_the_native_turn_exactly_on_its_prescribed_memory
title: When the native knock and fixed wire realize a field turn with all raw marks restored
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 099 whole field, 105 compensation, 107 record 161, and the staged 097 execution and phase proofs.
status: Computation on the supplied original world and prescribed memory.
statement: The physical word realizes the target exactly when the raw memory agrees, and all original continuation and execution comparisons hold.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed
 or narrowed, or that Born is derived.
-/
import Definitions.Def_APFSeeker_TheKnownMemoryTurnOfTrial091
import Definitions.Def_APFSeeker_SharedWordsFromContinued91
import Definitions.Def_APFSeeker_SharedWordsFromServiceLocal92
import Theorems.Thm_APFSeeker_the_compact_097_certificate_held_two_member_families_on_the_canonical_domain_their_retained_finish_and_the_two_family_ends

set_option autoImplicit false

open LawsOfForm APFMark.Inside APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
open APFOne APFOne.OccupiedFlight APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open Seeker.Contact (Memory)
open Seeker.Dispatch (Room keys)
open Seeker.Lineage092 (filterInput92)

namespace Seeker.Whole099

/-- The exact quarter turn applies the same multiplication by i at every pair of sites. -/
theorem fieldTurn99 (F : TwoWaysGrid.JField) : turnField F = CornerScalar.field (0,1) F := by
  funext p q
  apply Prod.ext <;> apply Num4.ext <;>
    simp [turnField,turnJ,turnInPlace,uTurn,qmul,CornerScalar.field,
      CornerScalar.joint,CornerScalar.num,TwoWays.cmul]

/-- The existing six native flight ticks commute with the scalar in the writer input. -/
theorem filterTurn99 (x : Room) :
    filterInput92 (act knock x) = CornerScalar.joint (0,1) (filterInput92 x) := by
  change TwoWaysGrid.gainPair false ((APFOne.LoadedInlet.fly (APFOne.LoadedInlet.fly (turnField x.1.2))) site site) = _
  simp only [fieldTurn99,APFOne.LoadedInlet.fly,(CornerScalar.tick (0,1) _ _).2]
  exact CornerScalar.project (0,1) false _

end Seeker.Whole099

namespace Seeker.Compensated105

/-- The last fragment writes every prescribed raw form regardless of its input. -/
theorem writesFixed (m : Memory) (z : Room) :
    Executes step (setFixed m) z (z.1,m) ∧ charge (setFixed m) ⊆ keys := by
  have h : runWire twoModulators.dims (fixedWire m) z.2 = m := by
    apply Prod.ext
    · funext i
      exact an_arrangement_written_as_an_expression_is_drawn_as_itself _ _ _
    · funext j
      exact an_arrangement_written_as_an_expression_is_drawn_as_itself _ _ _
  refine ⟨⟨(z.1,m),⟨trivial,Prod.ext rfl h.symm⟩,rfl⟩,?_⟩
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators (fixedWire m))) ∪ ∅ ⊆ keys
  rw [Finset.union_empty]
  exact Seeker.Dispatch.wireCost _

/-- Both fragments use only the addresses of the original server. -/
theorem turnKeys (m : Memory) : charge (turnFixed m) ⊆ keys := by
  have h := bill_at_every_phase 1 site
  change keptFrag gTwo gTwo gTwo knock ∪ _ = keys at h
  exact Finset.union_subset (h ▸ Finset.subset_union_left)
    (writesFixed m (occTwo site)).2

/-- On its prescribed raw-memory sector the fixed word realizes a common field turn.
The whole book and memory, every budgeted continuation, and every typed execution agree. -/
theorem fixedSector (m : Memory) (x : Room) (hm : x.2 = m) :
    Executes step (turnFixed m) x (turned x) ∧
    (turned x).1.1 = x.1.1 ∧ (turned x).2 = x.2 ∧
    (turned x).1.2 = CornerScalar.field (0,1) x.1.2 ∧
    (∀ C, InClass C gTwo (turned x) = InClass C gTwo x) ∧
    (∀ w : WordFrom Fr gTwo, (∃ y, Executes step w.2 (turned x) y) ↔
      ∃ y, Executes step w.2 x y) := by
  have corr : ((act knock x).1,m) = turned x :=
    Prod.ext (Prod.ext rfl (Seeker.Whole099.fieldTurn99 _)) hm.symm
  exact ⟨⟨act knock x,⟨trivial,rfl⟩,corr ▸ (writesFixed m (act knock x)).1⟩,rfl,rfl,rfl,
    fun C => CornerScalar.profile C (0,1) (by decide) x,
    fun w => CornerScalar.word (0,1) (by decide) w.2 x⟩

/-- Equality of the entire raw memory is the exact condition on the word. -/
theorem fixedSectorIff (m : Memory) (x : Room) :
    Executes step (turnFixed m) x (turned x) ↔ x.2 = m := by
  refine ⟨fun run => ?_,fun eq => (fixedSector m x eq).1⟩
  have actual : Executes step (turnFixed m) x ((act knock x).1,m) :=
    ⟨act knock x,⟨trivial,rfl⟩,(writesFixed m _).1⟩
  exact congrArg Prod.snd ((Seeker.Pair083.reached83 _ run).symm.trans
    (Seeker.Pair083.reached83 _ actual))

/-- Compare the full original book and raw memory, budgeted profiles, and unbudgeted
execution of every typed word at the two endpoints. -/
theorem endpointComparison (C : NNReal) (x : Room) :
    Seeker.Lineage091.keptData91 (turned x) = Seeker.Lineage091.keptData91 x ∧
    InClass C gTwo (turned x) = InClass C gTwo x ∧
    ∀ w : WordFrom Fr gTwo, (∃ y, Executes step w.2 (turned x) y) ↔ ∃ y, Executes step w.2 x y :=
  ⟨rfl,CornerScalar.profile C (0,1) (by decide) x,fun w => CornerScalar.word (0,1) (by decide) w.2 x⟩

end Seeker.Compensated105
