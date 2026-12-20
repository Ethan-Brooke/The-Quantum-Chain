/-
APF Foundation Ledger — private research, Seeker 269
name: APFSeeker_the_original_write_can_be_inverted_with_exactly_the_omitted_data
title: The writer output together with the complementary field and old bit determines the full incoming room
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28 on typed continuation, Paper 5 Supplement v7.33 on instrument accounting, TwoWaysGrid, Raw267 and Balance268.
statement: The writer output together with the complementary field and old bit determines the full incoming room. Supplied original world and source. The timing is chosen.
note: Private research under record 196. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
-/
import Theorems.Thm_APFSeeker_the_two_parts_account_for_every_field_entry_and_their_squared_weights

set_option autoImplicit false

namespace Seeker.Remainder269

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne
open APFPaper6.TwoWays (Joint2 jadd cmul)
open APFPaper6.TwoWaysGrid (JField zeroJ onlyAtJ tickFirst tickSecond gainPair swapJ)
open APFOne.CornerScalar (joint field num state)
open APFOne.WriterBoundary (addField)
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (sameWord)
open Seeker.Contact (Memory)
open Seeker.Fork240 (history ready)
open Seeker.Source241 (written)
open Seeker.Arrival255 (src)
open Seeker.Home263 (start)
open Seeker.Order264 (cornerPath)
open Seeker.Return (satisfies cls)
open APFOne.LoadedInlet (fly)
open APFPaper6.TwoWaysGrid (gainPair)
open Seeker.Home263 (home)
open Seeker.Match128 (six)
open Seeker.Reference252 (localRing current unturned)
open Seeker.Contact249 (output headRead)
open Seeker.Origin248 (entrance)
open Seeker.RingTest (D J)

open Seeker.Raw267 (arrival here incoming reference rows)
open Seeker.FieldLap130 (afterLap lap)
open Seeker.Order264 (toCorner meet)

theorem restore (x w : Room) (h : step gTwo gTwo (TurnWriter.writer site) x w) :
    joinBack w (rest x.1.2) (x.1.1 Write259.key) = x := by
  obtain ⟨_,rfl⟩ := (WriterBoundary.writer_rule site _ _).mp h
  change ((Function.update (Function.update x.1.1 Write259.key true)
      Write259.key (x.1.1 Write259.key), addField (kept x.1.2) (rest x.1.2)),x.2) = x
  rw [splitField,Function.update_idem,Function.update_eq_self]

theorem sameOutput (x y w : Room)
    (a : step gTwo gTwo (TurnWriter.writer site) x w)
    (b : step gTwo gTwo (TurnWriter.writer site) y w) :
    x = y ↔ rest x.1.2 = rest y.1.2 ∧ x.1.1 Write259.key = y.1.1 Write259.key := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,k⟩
    have eq := restore x w a
    rw [h,k,restore y w b] at eq
    exact eq.symm

theorem recoverable {D : Type} (domain : Room → Prop)
    (extra : Room → D) (decode : Room → D → Room)
    (h : ∀ x w, domain x → step gTwo gTwo (TurnWriter.writer site) x w →
      decode w (extra x) = x) (x y w : Room) (dx : domain x) (dy : domain y)
    (a : step gTwo gTwo (TurnWriter.writer site) x w)
    (b : step gTwo gTwo (TurnWriter.writer site) y w) :
    extra x = extra y → rest x.1.2 = rest y.1.2 ∧ x.1.1 Write259.key = y.1.1 Write259.key := by
  intro eq
  have t := h x w dx a
  rw [eq,h y w dy b] at t
  exact (sameOutput x y w a b).mp t.symm

end Seeker.Remainder269
