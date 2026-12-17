/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_the_physical_substitute_for_the_site_reading_exists_exactly_below_the_fourth_address
title: Full task and paid continuation equivalence for a single signed target are attainable precisely with no fourth address available
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: Full task and paid continuation equivalence for a single signed target are attainable precisely with no fourth address available. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_unmodified_writer_after_every_even_return_has_a_common_complete_room_with_the_single_exchange_comparison
import Theorems.Thm_APFSeeker_even_an_expensive_candidate_cannot_match_the_paid_site_readings_when_a_fourth_address_fits

set_option autoImplicit false
namespace Seeker.Scope214
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWaysGrid (JField zeroJ tickSecond onlyAtJ)
open APFPaper6.MarkGrid (tickField ahead behind)
open APFPaper6.MarkWorld (relay)
open APFOne.TicksBeforePair (site)
open APFOne.WeylStep APFOne.DiracWalk
open Seeker.Dispatch (Room keys)
open Seeker.Trial150 (launch Complete)
open Seeker.Orbit101 (room101 laps101)
open Seeker.Coupling (height)
open Seeker.Mirror209 Seeker.Profile210 Seeker.Relay212 Seeker.Hands213
open APFSib.MirrorNode
open Complex Matrix
noncomputable section

open APFOne.OccupiedFlight
open APFOne.CornerScalar (state)
open Seeker.FlightSymbol (gain)

theorem thresholdIff (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n : ℕ) (c d : ℤ) (nc : c ≠ 0) (nd : d ≠ 0) :
    (∃ (u : Word Fr gTwo gTwo) (z : Room),
      Complete C hr b (Coupling.trial.append u) z ∧
      ∀ {t : Ctx} (w : Word Fr gTwo t),
        InClass C gTwo (launch b) ⟨t,(Coupling.trial.append u).append w⟩ ↔
        paid C (signed c d (endpoint (n+1))) ⟨t,w⟩) ↔ cap C gTwo < 4 := by
  constructor
  · rintro ⟨u,z,h,m⟩
    by_contra! big
    exact fromService C hc hr b big n c d nd u z h.1 (fun w => (m w).symm)
  · intro small
    obtain ⟨p,_,_,_,f⟩ := oldOnly C hc hr b (n+1) 0 c d nc
    exact ⟨laps101 (n+1),endpoint (n+1),p,fun w => f small w⟩

theorem records (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n k : ℕ) (d : ℤ) :
    let x := room101 k (signed 1 d (endpoint n))
    let y := endpoint (n+k)
    HeldGrid138.OriginalRun C hr b 0 ∧ Complete C hr b Coupling.trial served ∧
    Complete C hr b (nextFront (n+k)) y ∧ Seeker.Return.satisfies C hr x ∧
    inView x y ∧ ((∃ z, Executes step old x z) ↔ (n+k)%2 = 0) ∧
    (∀ z, Executes step old x z ↔ Executes step old y z) ∧
    ((n+k)%2 = 0 →
      let z := state (gain (n+k)) served
      Complete C hr b ((nextFront (n+k)).append old) z ∧
      Executes step old y z ∧ Executes step old x z) := by
  obtain ⟨h,j,_,_,_,_⟩ := intact C hc hr b n
  obtain ⟨p,q,f,e,_⟩ := oldOnly C hc hr b n k 1 d one_ne_zero
  refine ⟨h,j,p,q,f,e,erasure n k d,?_⟩
  intro even
  obtain ⟨a,t,r,_⟩ := sameRoom C hc hr b n k d even
  exact ⟨a,t,r⟩
end

end Seeker.Scope214
