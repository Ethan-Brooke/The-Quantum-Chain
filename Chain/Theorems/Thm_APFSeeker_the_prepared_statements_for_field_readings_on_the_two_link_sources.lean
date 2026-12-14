/-
APF Foundation Ledger — tree candidate, 2026-12-13, Seeker 144
name: APFSeeker_the_prepared_statements_for_field_readings_on_the_two_link_sources
title: Prepared in the field readings on the two link sources
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Seeker 144, Prepared144.lean and its original source and build records.
statement: Read the eight edges of an actual predecessor in the original B06 context mathematically. Any typed preparation reaching the named trial preserves this value. Its charge is included, and the suffix budget is assessed at the actual original context.
-/
import Theorems.Thm_APFSeeker_the_boundary_statements_for_field_readings_on_the_two_link_sources

set_option autoImplicit false

namespace Seeker.Prepared144

open APFPaper1.Continuation APFOne APFOne.Quarter

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Boundary144 (perimeter)

/-- Read the eight edges of an actual predecessor in the original B06 context mathematically. Any
    typed preparation reaching the named trial preserves this value. Its charge is
    included, and the suffix budget is assessed at the actual original context. -/
theorem named (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool) (k : Fin 2)
    (A : PlanarTrial142.Flux) (t r side : Bool) (box : Reference143.Matches A t r)
    (p : Word Fr gTwo gTwo) (a : StQ gTwo) (z : ℤ)
    (prepares : Executes stepQO p a (Trial143.launch (Patterns139.links A) b)) :
    let w := Word143.full k side
    let y := Word143.terminal (Trial143.serviceEnd (Patterns139.links A) k) side
    let matchSide := perimeter a.1.2.1 z = (if side then 0 else 2)
    HeldGrid138.OriginalRun C hr b k ∧
    (∀ v, Executes stepQO (p.append w) a v ↔ matchSide ∧ v = y) ∧
    charge (p.append w) = charge p ∪ Word143.paid side ∧
    (InClassQO C gTwo a ⟨gTwo,p.append w⟩ ↔
      matchSide ∧ calibration gTwo (charge p ∪ Word143.paid side) ≤ cap C gTwo) ∧
    (matchSide → Return.satisfies C hr (y.1.1,y.2) ∧
      y.1.1.1 PlanarTrial142.pickKey = true ∧ y.1.1.1 (Word143.key side) = true ∧
      ∀ {j : Ctx} (u : Word Fr gTwo j), InClassQO C gTwo a ⟨j,(p.append w).append u⟩ ↔
        (∃ v, Executes stepQO u y v) ∧ calibration gTwo ((charge p ∪ Word143.paid side) ∪ charge u) ≤ cap C gTwo) := by
  intro w y matchSide
  obtain ⟨original,_,_,_,_,_,_,_,run,paid,_,_,rest⟩ := Receiver143.named C hc hr b k A t r side box
  have inherited : Patterns139.links A = a.1.2.1 := congrArg Prod.fst (Origin142.keepsLinks p prepares)
  have key : matchSide ↔ side = (t ^^ r) := by
    change perimeter a.1.2.1 z = _ ↔ _
    rw [← inherited,Boundary144.value A t r box z]
    cases t <;> cases r <;> cases side <;> decide
  have combined (v : StQ gTwo) : Executes stepQO (p.append w) a v ↔ matchSide ∧ v = y := by
    constructor
    · intro hv
      obtain ⟨m,hm,ht⟩ := (executes_append stepQO _ _ _ _).mp hv
      have target := Trial142.uniqueEnd p hm prepares
      subst m
      obtain ⟨ok,e⟩ := (run v).mp ht
      exact ⟨key.mpr ok,e⟩
    · rintro ⟨ok,rfl⟩
      exact (executes_append stepQO _ _ _ _).mpr ⟨_,prepares,(run _).mpr ⟨key.mp ok,rfl⟩⟩
  have cost : charge (p.append w) = charge p ∪ Word143.paid side := by rw [charge_append,paid]
  refine ⟨original,combined,cost,?_,?_⟩
  · change ((∃ v, Executes stepQO (p.append w) a v) ∧ calibration gTwo (charge (p.append w)) ≤ _) ↔ _
    rw [cost]
    apply and_congr_left
    intro _
    exact ⟨fun ⟨v,hv⟩ => ((combined v).mp hv).1,fun ok => ⟨y,(combined y).mpr ⟨ok,rfl⟩⟩⟩
  · intro ok
    obtain ⟨task,pick,entry,_⟩ := rest (key.mp ok)
    refine ⟨task,pick,entry,?_⟩
    intro j u
    simpa only [cost] using Trial142.suffix C (p.append w) ((combined y).mpr ⟨ok,rfl⟩) u

end Seeker.Prepared144
