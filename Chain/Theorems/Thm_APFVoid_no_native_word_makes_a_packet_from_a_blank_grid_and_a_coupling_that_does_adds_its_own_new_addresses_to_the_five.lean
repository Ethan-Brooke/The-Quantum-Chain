/-
name: APFVoid_no_native_word_makes_a_packet_from_a_blank_grid_and_a_coupling_that_does_adds_its_own_new_addresses_to_the_five
title: No native word makes a packet from a blank grid, and a coupling that does adds its own new addresses to the five
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. Every native word takes a blank field to a blank field, whatever the memory.
 2. From the one-packet start, after any calibrated prefix, a native word that keeps the reference leaves the second port empty.
 3. If a coupling supplies the calculated packet, the native receiver's offer costs five and the coupling's new addresses.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheBlankField
import Theorems.Thm_APFVoid_with_the_left_packet_taken_away_the_mounted_copy_still_writes_and_an_independent_source_at_the_right_port_would_not
import Theorems.Thm_APFVoid_the_reference_and_the_signal_can_be_followed_apart_through_the_actual_word_and_add_to_the_field_reached
import Definitions.Def_APFVoid_ACandidateThatAddsTheCalculatedPacketAtTheRightPort
import Definitions.Def_APFVoid_TheSignalPacketOfWriter093InARoomByItself

set_option autoImplicit false

namespace Astra.SecondBoundary093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (JField zeroJ)

open OccupiedFlight (charge charge_append)

open Seeker.Frame194 (reading)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open PortDelivery093 (start finish)

open SecondControl093 (expose openWord launch)

open SecondPort093 (inject RPort)

open SecondDisplay093 (signed)

open NativeKeeper093 (root offer)

open NativeInletBill093 (dial)

private theorem zeroNumber (v : Num4) (e : v = nadd v v) : v = ⟨0,0,0,0⟩ := by
  cases v
  simp [Num4.ext_iff,nadd] at e ⊢
  omega

/-- Every spatial action of a native word is homogeneous. Even a word selected by a
    nonblank modulator cannot produce a packet on a completely blank starting grid. -/
theorem blank {g h : Ctx} (u : Word Fr g h) (s : St g) (z : s.1.2 = empty) :
    (FieldContinuation.terminal u s).1.2 = empty := by
  have eq : s.1.2 = WriterBoundary.addField s.1.2 s.1.2 := by rw [z]; rfl
  have a := FieldSummands093.throughWord u s s s eq
  funext p q
  let J := (FieldContinuation.terminal u s).1.2 p q
  have point : J = TwoWays.jadd J J := congrFun (congrFun a p) q
  exact Prod.ext (zeroNumber _ (congrArg Prod.fst point)) (zeroNumber _ (congrArg Prod.snd point))

/-- Actual calibrated prefixes, arbitrary subsequent native words, and either retained-reference
    test, on the historical one-packet start. The statement permits a different word at every dial. -/
theorem nativeAtPort (m : Memory) (n k : Fin 4) (u : LocalWord) {y : Room}
    (cal : Executes step (KeptSign093.settingWord n k) (start m) (KeptSign093.controlRoom m n k))
    (go : Executes step u (expose (start m) n k) y)
    (ref : FixedTrials093.retained m ((openWord n k).append u) y) :
    RPort y.1.2 = zeroJ ∧ ¬ ∃ z, Executes step sameWord.val.2 y z := by
  have pre := SecondControl093.run (start m) n k cal
  have h := FiveTrials093.outcomes m ((openWord n k).append u)
    ((executes_append step _ _ _ _).mpr ⟨_,pre,go⟩) ref
  exact ⟨h.2.1,h.2.2.2.2.2⟩

private theorem unionCount (A B : Finset (Rec gTwo)) :
    (A ∪ B).card = A.card + (B \ A).card := by
  have diff : (A ∪ B) \ A = B \ A := by
    ext r; simp only [Finset.mem_sdiff,Finset.mem_union]; tauto
  have card := Finset.card_sdiff_of_subset (Finset.subset_union_left (s₁:=A) (s₂:=B))
  rw [diff] at card
  have le := Finset.card_le_card (Finset.subset_union_left (s₁:=A) (s₂:=B))
  omega

/-- If a coupling supplies the calculated one-port update, the two active preparations
    feed the five-address native receiver. Its price includes every extra coupling address. -/
theorem receiver (m : Memory) : ∃ n : Fin 4, ∀ d : Bool,
    let k := dial d
    let w := openWord n k
    let x := expose (start m) n k
    let s := SecondPort093.accepted (inject (reading x) x.1.2) x
    Executes step w (start m) x ∧ s = root d x.2 ∧
    (∀ t, InClass 3 gTwo s ⟨gTwo,offer d t⟩ ↔ d=t) ∧
    (charge (w.append (offer d true))).card = 5 ∧
    ∀ extra : Finset (Rec gTwo),
      (charge (w.append (offer d true)) ∪ extra).card =
        5 + (extra \ charge (offer d true)).card := by
  obtain ⟨n,h⟩ := SecondPort093.comparison m
  refine ⟨n,?_⟩; intro d k w x s
  obtain ⟨go,_,fee,field,_,_,act,_,_,_⟩ := h k
  change inject (reading x) x.1.2 = InletRelay093.route (InletControl093.setting k) PortFlight093.seed at act
  have book : x.1.1 = (fun _ => false) := rfl
  have eq : s = root d x.2 := by
    refine Prod.ext (Prod.ext book ?_) rfl
    change inject (reading x) x.1.2 = NativeFringe093.input d
    rw [act,InletRelay093.exactField]; cases d <;> rfl
  have sub : keys ⊆ charge (offer d true) := by
    change keys ⊆ charge (((NativeKeeper093.prep d).append Seeker.Coupling.trial).append _)
    rw [charge_append,charge_append,Seeker.Coupling.cost.2.1]
    exact (Finset.subset_union_right).trans Finset.subset_union_left
  have price : charge (w.append (offer d true)) = charge (offer d true) := by
    rw [charge_append,Finset.union_eq_right.mpr (fee.trans sub)]
  have size : (charge (offer d true)).card = 5 := by rw [NativeKeeper093.addressCount]; cases d <;> rfl
  refine ⟨go,eq,?_,(congrArg Finset.card price).trans size,?_⟩
  · intro t; rw [eq,NativeInletBill093.exactlyFive]; simp
  · intro extra; rw [price,unionCount,size]

end Astra.SecondBoundary093
