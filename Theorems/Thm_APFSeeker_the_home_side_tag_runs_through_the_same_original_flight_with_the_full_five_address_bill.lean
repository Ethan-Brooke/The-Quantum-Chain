/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 135
name: APFSeeker_the_home_side_tag_runs_through_the_same_original_flight_with_the_full_five_address_bill
title: The original service, native source tag, common flight and retained reread together cost five addresses
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 135. Paper 24 Supplement v1.5, the original two-way grid, B06 service, and the reached field of flight 134.
statement: The tagged source, exact original flight and native reread separate both contributions, with the original carried task and five-address whole bill.
-/
import Theorems.Thm_APFSeeker_each_native_source_side_tag_keeps_its_own_contribution_at_the_same_output_port
set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFOne APFOne.TurnWriter
open APFOne.TicksBeforePair (site)
open APFOne.OccupiedFlight (charge charge_append)
open Seeker.Pair083 (named83)
open Seeker.Dispatch (keys)
open Seeker.Return (satisfies)
namespace Seeker.SourceTag135

private theorem canRead (s : Bool) (z : Dispatch.Room)
    (on : z.1.1 (Close124.entry site s) = true) : Executes step (readBack s) z z := by
  exact ⟨z,⟨on,rfl⟩,rfl⟩

theorem tagService (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) :
    satisfies C hr home ∧ satisfies C hr (tagged s) ∧ satisfies C hr (atPort s) := by
  obtain ⟨_,_,_,_,_,_,met,_,_,_,_,_,_⟩ :=
    Run128.served C hc hr false named83 (Match128.firstOpen128 false named83) (Match128.pairOpen128 false named83)
  have kept := Close124.served C hr site s home met
  exact ⟨met,kept,NativeFlight134.fullTask C hr false 4 _ (NativeFlight134.fullTask C hr true 4 _ kept)⟩

theorem localRun (s : Bool) :
    Executes step (Close124.close site s) home (tagged s) ∧
    Executes step NativeFlight134.flight (tagged s) (atPort s) ∧
    Executes step (readBack s) (atPort s) (atPort s) :=
  ⟨Close124.run site s home (opens s), NativeFlight134.execute _, canRead s _ (tagBook s).1⟩

theorem totalRun (s : Bool) {x : Dispatch.Room}
    (ran : Executes step Match128.word x home) : Executes step (word s) x (atPort s) := by
  obtain ⟨a,b,c⟩ := localRun s
  exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
    ⟨_,(executes_append step _ _ _ _).mpr ⟨home,ran,a⟩,b⟩,c⟩

theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (s : Bool) :
    let x := FirstPairRecord.start site false named83
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    Derivation.sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    Executes step Derivation.sameWord.val.2 (Match128.prepared false named83) home ∧
    InClass C gTwo (Match128.prepared false named83) Derivation.sameWord.val ∧
    charge Derivation.sameWord.val.2 = keys ∧ Executes step Match128.word x home ∧
    charge Match128.word = insert Match128.key keys ∧ (∀ ε, Price086.bill86 ε Match128.word = 4*ε) ∧
    satisfies C hr home ∧ Executes step (Close124.close site s) home (tagged s) ∧ satisfies C hr (tagged s) ∧
    Executes step NativeFlight134.flight (tagged s) (atPort s) ∧
    Executes step (readBack s) (atPort s) (atPort s) ∧ Executes step (word s) x (atPort s) ∧
    satisfies C hr (atPort s) ∧ (atPort s).1.1 (Close124.entry site s) = true ∧
    (atPort s).1.1 (Close124.entry site (!s)) = false ∧
    (Field134.port (atPort s).1.2 = if s then (-256,256) else (-768,-768)) ∧
    charge (word s) = paid s ∧ (∀ ε, Price086.bill86 ε (word s) = 5*ε) ∧
    (InClass C gTwo x ⟨gTwo,word s⟩ ↔ 5 ≤ cap C gTwo) ∧
    (∀ {j : Ctx} (u : Word Fr gTwo j), InClass C gTwo x ⟨j,(word s).append u⟩ ↔
      (∃ v, Executes step u (atPort s) v) ∧ calibration gTwo (paid s ∪ charge u) ≤ cap C gTwo) := by
  intro x
  obtain ⟨own,member,_,serve,ad,_,met,run,three,four,bill,_,_⟩ :=
    Run128.served C hc hr false named83 (Match128.firstOpen128 false named83) (Match128.pairOpen128 false named83)
  obtain ⟨tag,fl,check⟩ := localRun s
  have whole := totalRun s run
  obtain ⟨_,mt,mf⟩ := tagService C hc hr s
  have sz : calibration gTwo (charge (word s)) = 5 := (charged s).1 ▸ (charged s).2
  refine ⟨own,member,serve,ad,three,run,four,bill,met,tag,mt,fl,check,whole,
    mf,
    (tagBook s).1,(tagBook s).2,contribution s,(charged s).1,?_,?_,?_⟩
  · intro ε
    change ε * calibration gTwo (charge (word s)) = _
    rw [sz,mul_comm]
  · change ((∃ v, Executes step (word s) x v) ∧ calibration gTwo (charge (word s)) ≤ _) ↔ _
    rw [sz]
    exact and_iff_right ⟨_,whole⟩
  · intro j u
    rw [← (charged s).1]
    exact Close124.fitsAfter C (word s) whole u

end Seeker.SourceTag135
