/-
name: APFVoid_the_reference_and_the_emitter_stay_on_opposite_parities_under_every_native_word_so_with_the_reference_live_at_home_neither_port_gets_anything_from_it
title: The reference and the emitter stay on opposite parities under every native word, so with the reference live at home neither port gets anything from it
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Under any native word two fields on opposite parities of the second way's x stay on opposite ones, each followed apart.
 2. The reference starts on the even one and the emitter on the odd. So if any of the reference is at home at the end, the emitter
    gives nothing at either port, on the two added too.
note: For this choice of emitter sites. The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_FieldsOnOneParityOfTheSecondWaysXAndWhatANativeFragmentDoesToIt
import Theorems.Thm_APFVoid_the_reference_and_the_signal_can_be_followed_apart_through_the_actual_word_and_add_to_the_field_reached
import Definitions.Def_APFVoid_TheSignalPacketOfWriter093InARoomByItself

set_option autoImplicit false

namespace Astra.EmitterParity093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ tickFirst tickSecond)

open TicksBeforePair (site)

open Seeker.Ports093 (port93)

open APFOne.Seeker.IndependentInlet (emit rowPackets lowB highB)

open FieldContinuation (terminal)

private theorem first (k : Fin 3) {b : Bool} {F : JField} (h : supported b F) :
    supported b (tickFirst k F) := by
  intro p q e
  simp [tickFirst,MarkGrid.tickField,TwoWaysGrid.swapJ,MarkWorld.relay,fun r => h r q e,zeroJ]

private theorem second (k : Fin 3) {b : Bool} {F : JField} (h : supported b F) :
    supported (shift k b) (tickSecond k F) := by
  intro p q e
  have lo : (MarkGrid.behind k q).x % 2 ≠ parity b := by
    fin_cases k <;> cases b <;> simp [MarkGrid.behind,shift,parity] at e ⊢ <;> omega
  have hi : (MarkGrid.ahead k q).x % 2 ≠ parity b := by
    fin_cases k <;> cases b <;> simp [MarkGrid.ahead,shift,parity] at e ⊢ <;> omega
  simp [tickSecond,MarkGrid.tickField,MarkWorld.relay,h p _ lo,h p _ hi,zeroJ]

private theorem make (way : Bool) (q : V3) (s : Bool) {b : Bool} {F : JField} (h : supported b F) :
    supported b (TwoWaysGrid.madeF way q s F) := by
  intro p r e
  cases way with
  | false =>
    by_cases c : r=q
    · subst r; cases s <;> simp [TwoWaysGrid.madeF,TwoWaysGrid.madeSecondF,
        TwoWays.gainSecond,MarkWorld.partOn,h p q e,zeroJ]
    · simp [TwoWaysGrid.madeF,TwoWaysGrid.madeSecondF,c]
  | true =>
    by_cases c : p=q
    · subst p; cases s <;> simp [TwoWaysGrid.madeF,TwoWaysGrid.madeFirstF,
        TwoWays.gainFirst,h q r e,zeroJ]
    · simp [TwoWaysGrid.madeF,TwoWaysGrid.madeFirstF,c]

private theorem pair (q : V3) (s : Bool) {b : Bool} {F : JField} (h : supported b F) :
    supported b (TwoWaysGrid.madePairF q s F) := by
  intro p r e
  by_cases test : p=q ∧ r=q
  · obtain ⟨rfl,rfl⟩ := test
    cases s <;> simp [TwoWaysGrid.madePairF,TwoWaysGrid.onlyAtJ,TwoWaysGrid.gainPair,h _ _ e,zeroJ]
  · simp [TwoWaysGrid.madePairF,TwoWaysGrid.onlyAtJ,test]

private theorem turned {b : Bool} {F : JField} (h : supported b F) : supported b (turnField F) := by
  intro p q e; rw [show turnField F p q = turnJ (F p q) from rfl,h p q e]; rfl

private theorem propagate {g h : Ctx} (f : Fr g h) (s : St g) (b : Bool) (hp : supported b s.1.2) :
    supported (swapFor f b) (act f s).1.2 := by
  cases f with
  | marks => exact hp
  | knockBoth => exact turned hp
  | grid _ op =>
    cases op with
    | tick1 => exact first _ hp
    | tick2 => exact second _ hp
    | rd | rdPair => exact hp
    | mk w q d => exact make w q d hp
    | mkPair q d => exact pair q d hp

private theorem opposite {g h : Ctx} (f : Fr g h) (b : Bool) :
    swapFor f (!b) = !(swapFor f b) := by
  cases f with
  | marks | knockBoth => rfl
  | @grid c _ _ op => cases op with
    | tick2 =>
      change shift (c.2+1) (!b) = !(shift (c.2+1) b)
      unfold shift; split <;> rfl
    | rd | rdPair | mk | mkPair | tick1 => rfl

/-- The same native word changes the second coordinate's parity for both fields together.
    The shadow fields need not satisfy the guards separately. -/
theorem locked {g h : Ctx} (w : Word Fr g h) (r s : St g) (b : Bool)
    (ref : supported b r.1.2) (sig : supported (!b) s.1.2) :
    ∃ c, supported c (terminal w r).1.2 ∧ supported (!c) (terminal w s).1.2 := by
  induction w generalizing b with
  | nil => exact ⟨b,ref,sig⟩
  | cons f w ih =>
    exact ih _ _ _ (propagate f r b ref) ((opposite f b) ▸ propagate f s (!b) sig)

theorem emitted (a b : ℤ × ℤ) : supported true (emit a b) := by
  intro p q off
  have away (v : V3) (odd : v.x % 2 = 1) : q ≠ v := by
    rintro rfl; exact off odd
  have l := away APFOne.Seeker.TicksBeforePair.low (by decide)
  have h := away APFOne.Seeker.TicksBeforePair.high (by decide)
  have l' := away lowB (by decide)
  have h' := away highB (by decide)
  by_cases e : p=APFOne.Seeker.TicksBeforePair.site <;> simp [emit,rowPackets,e,l,h,l',h',zeroJ]

theorem baseline : supported false (Seeker.Coupling.source false) ∧ supported false PortFlight093.seed := by
  constructor <;> intro p q off
  · have ne : q ≠ site := by rintro rfl; exact off rfl
    simp [Seeker.Coupling.source,TwoWaysGrid.onlyAtJ,ne]
  · apply PortDelivery093.noHiddenPacket
    rintro ⟨_,a | b⟩
    · subst q; exact off rfl
    · subst q; exact off rfl

/-- The isolated reference (or the original one-packet field) and this particular emitter
    cannot both contribute at the required plane at the same cut, under any finite native word. -/
theorem obstruction {g h : Ctx} (w : Word Fr g h) (r s : St g) (a b : ℤ × ℤ)
    (stationary : r.1.2=Seeker.Coupling.source false ∨ r.1.2=PortFlight093.seed)
    (packet : s.1.2=emit a b) (live : (terminal w r).1.2 site site ≠ zeroJ) :
    ∀ (p q : V3), q.x % 2 = 0 → (terminal w s).1.2 p q = zeroJ := by
  have even : supported false r.1.2 := stationary.elim (fun e => e ▸ baseline.1) (fun e => e ▸ baseline.2)
  obtain ⟨c,r0,s0⟩ := locked w r s false even (packet ▸ emitted a b)
  cases c
  · intro p q e; exact s0 p q (by rw [e]; decide)
  · exact (live (r0 site site (by decide))).elim

/-- On an actual superposed input, recovering a nonzero reference contribution at home
    leaves both 093 port readings equal to the readings with the emitter omitted. -/
theorem ports {g h : Ctx} (w : Word Fr g h) (x r s : St g) (a b : ℤ × ℤ)
    (stationary : r.1.2=Seeker.Coupling.source false ∨ r.1.2=PortFlight093.seed)
    (packet : s.1.2=emit a b) (sum : x.1.2 = WriterBoundary.addField r.1.2 s.1.2)
    (live : (terminal w r).1.2 site site ≠ zeroJ) (d : Bool) :
    (terminal w x).1.2 site (port93 d) = (terminal w r).1.2 site (port93 d) := by
  have e := obstruction w r s a b stationary packet live site (port93 d) (by cases d <;> rfl)
  rw [FieldSummands093.throughWord w x r s sum]
  change TwoWays.jadd _ _ = _
  rw [e]; apply Prod.ext <;> apply Num4.ext <;> simp [TwoWays.jadd,nadd,zeroJ]

end Astra.EmitterParity093
