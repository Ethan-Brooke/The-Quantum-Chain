/-
APF Foundation Ledger — private research, Seeker 214
name: APFSeeker_the_unmodified_writer_after_every_even_return_has_a_common_complete_room_with_the_single_exchange_comparison
title: At any insertion depth and any subsequent even total return the actual writer reaches the same room as the comparison with straight coefficient one
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, rows 1655 and 1982, Sib 518, Seeker 210 and 213.
statement: At any insertion depth and any subsequent even total return the actual writer reaches the same room as the comparison with straight coefficient one. The original supplied trial and the tested observation are fixed. No general encoding claim.
note: No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_same_opposed_writer_erases_the_hidden_exchange_after_any_number_of_later_free_rounds
import Theorems.Thm_APFSeeker_the_original_served_writer_is_live_exactly_at_even_rounds_with_the_full_three_key_receipt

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

open Seeker.FlightSymbol (gain)
open APFOne.CornerScalar (state)
open APFOne.OccupiedFlight

theorem oldOnly (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n k : ℕ) (c d : ℤ) (nc : c ≠ 0) :
    let x := room101 k (signed c d (endpoint n))
    let y := endpoint (n+k)
    Complete C hr b (nextFront (n+k)) y ∧ Seeker.Return.satisfies C hr x ∧
    inView x y ∧ ((∃ z, Executes step old x z) ↔ (n+k)%2 = 0) ∧
    (cap C gTwo < 4 → ∀ {t : Ctx} (w : Word Fr gTwo t),
      InClass C gTwo (launch b) ⟨t,(nextFront (n+k)).append w⟩ ↔ paid C x ⟨t,w⟩) := by
  have h := (intact C hc hr b (n+k)).2.2.1
  have e : inView (room101 k (signed c d (endpoint n))) (endpoint (n+k)) := agreement nc (delayed n k c d)
  refine ⟨h,preservesTask C hr (x := endpoint (n+k)) rfl rfl h.2.2.1,e,
    (e old oldPrice).1.trans (captureIff _),?_⟩
  intro bound t w
  rw [belowFour e C bound]
  exact h.2.2.2.2.2 w

theorem sameRoom (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (b : Bool)
    (n k : ℕ) (d : ℤ) (h : (n+k)%2 = 0) :
    let z := state (gain (n+k)) served
    let w := (nextFront (n+k)).append old
    Complete C hr b w z ∧
    Executes step old (endpoint (n+k)) z ∧
    Executes step old (room101 k (signed 1 d (endpoint n))) z ∧
    ∀ {t : Ctx} (u : Word Fr gTwo t),
      InClass C gTwo (launch b) ⟨t,w.append u⟩ ↔ paid C z ⟨t,u⟩ := by
  obtain ⟨e,f⟩ := captures C hc hr b (n+k) h
  exact ⟨f,e,(erasure n k d _).mpr e,fun u => f.2.2.2.2.2 u⟩
end

end Seeker.Scope214
