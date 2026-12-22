/-
name: APFVoid_that_service_costs_the_three_original_keys_and_the_same_offer_is_refused_where_the_right_packet_was_supplied_though_the_display_is_the_same
title: That service costs the three original keys, and the same offer is refused where the right packet was supplied, though the display is the same
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. From a blank book every such preparation with the original service keeps exactly the three original keys: three epsilon.
 2. Two starts with one memory and one dial show the same +4. From the bare reference the service is allowed at five; with the
    right packet supplied, the flight runs and the writer refuses.
note: By Seeker 310's paid residual, on Sib's continuation profile. The supplied packet tests the reader and is no source. The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheReferenceWithTheRightPacketSupplied
import Theorems.Thm_APFVoid_on_the_bare_reference_a_native_word_that_gives_the_home_joint_back_leaves_every_field_as_it_was_and_the_old_service_still_runs

set_option autoImplicit false

namespace Astra.EmptyOffer093

open APFPaper1.Continuation APFPaper6 APFOne

open TicksBeforePair (site)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open Seeker.Probes310 (paid)

open OccupiedFlight (charge charge_append)

open NativeReference093 (clear clearFrag)

open SecondPort093 (reference RPort)

open SecondControl093 (launch openWord expose)

open PortFlight093 (writerAt packet)

private theorem cheapFrag {g h : Ctx} (f : Fr g h) (x : St g)
    (blank : x.1.1 = fun _ => false) (go : runs f x) (c : clearFrag f) :
    keptFrag gTwo g h f ⊆ keys ∧ (act f x).1.1 = fun _ => false := by
  cases f with
  | marks =>
    refine ⟨?_,blank⟩
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    exact (Finset.map_subset_map.mpr (Finset.subset_univ _)).trans Finset.subset_union_right
  | knockBoth =>
    refine ⟨?_,blank⟩
    rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
    exact (Finset.map_subset_map.mpr (Finset.subset_univ _)).trans Finset.subset_union_right
  | grid _ op =>
    cases op with
    | tick1 | tick2 => exact ⟨by simp [keptFrag,TiedGrid.kf],blank⟩
    | mk | mkPair => exact False.elim c
    | rd | rdPair =>
      change x.1.1 _ = true at go
      rw [blank] at go
      contradiction

private theorem cheapWord {g h : Ctx} (w : Word Fr g h) (x : St g) {y : St h}
    (blank : x.1.1 = fun _ => false) (go : Executes step w x y) (c : clear w) :
    charge w ⊆ keys := by
  induction w with
  | nil => exact Finset.empty_subset _
  | cons f w ih =>
    obtain ⟨_,⟨runs,rfl⟩,rest⟩ := go
    obtain ⟨cheap,still⟩ := cheapFrag f x blank runs c.1
    exact Finset.union_subset cheap (ih _ still rest c.2)

/-- The concrete paid residual on the empty-left launch. Any successful native prefix
    restoring home spends only original keys. The full service adds exactly the original
    three-key set. Its admission at a five-key allowance is therefore positive. -/
theorem prediction (m : Memory) (w : LocalWord) {y : Room}
    (go : Executes step w (launch m reference) y)
    (fixed : y.1.2 site site = FixedReference093.home) :
    charge (w.append sameWord.val.2) = keys ∧
    (∀ ε, Seeker.Price086.bill86 ε (w.append sameWord.val.2) = 3*ε) ∧
    paid 3 (launch m reference) w sameWord.val := by
  have c := NativeReference093.reference w (launch m reference) (by
    rw [Seeker.Pair083.reached83 w go]; exact fixed)
  have cheap := cheapWord w _ rfl go c
  have cost : charge (w.append sameWord.val.2) = keys := by
    change charge (w.append Seeker.Coupling.trial) = keys
    rw [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_right.mpr cheap]
  have sv := (EmptyLaunch093.service m w go fixed).2.2.2.2.2
  refine ⟨cost,Seeker.Service097.priced97 _ cost,?_,?_⟩
  · exact ⟨_,(executes_append step _ _ _ _).mpr ⟨_,go,sv⟩⟩
  · change ((charge (w.append sameWord.val.2)).card : NNReal) ≤ cap 3 gTwo
    rw [cost]
    have card : keys.card = 3 := by
      have h := ServingMotion.exact_bill site
      change (keys.card : NNReal) = 3 at h
      exact_mod_cast h
    rw [card]
    change (3 : NNReal) ≤ 3 + ((1+1 : ℕ) : NNReal)
    norm_num

theorem sameDial (m : Memory) :
    ∃ n : Fin 4, let w := openWord n 0
    let a := launch m reference
    let b := launch m supplied
    let u := expose a n 0
    let v := expose b n 0
    Executes step w a u ∧ Executes step w b v ∧
    Seeker.Frame194.reading u = Seeker.Frame194.reading v ∧
    SecondDisplay093.signed (Seeker.Frame194.reading u) = 4 ∧
    u.1.2 site site = v.1.2 site site ∧ RPort u.1.2 = TwoWaysGrid.zeroJ ∧
    RPort v.1.2 = (⟨0,0,4,0⟩,⟨-4,0,0,0⟩) ∧
    writerAt 2 u.1.2 = FixedControls093.kept (-4) ∧ writerAt 2 v.1.2 = TwoWaysGrid.zeroJ ∧
    Executes step Seeker.Coupling.motion v (Seeker.Lineage091.atSix91 v) ∧
    (¬ runs (TurnWriter.writer site) (Seeker.Lineage091.atSix91 v)) ∧
    paid 3 a w sameWord.val ∧ ¬ paid 3 b w sameWord.val := by
  obtain ⟨n,h⟩ := SecondControl093.independent m
  refine ⟨n,?_⟩; intro w a b u v
  obtain ⟨go,_,first,sign,_,number⟩ := h 0 reference
  obtain ⟨pre,_,second,other,_,_⟩ := h 0 supplied
  have field : u.1.2 = reference := congrArg Prod.snd first
  have withPacket : v.1.2 = supplied := congrArg Prod.snd second
  have home : u.1.2 site site = FixedReference093.home := by rw [field]; decide +kernel
  obtain ⟨_,quiet,live,_,_,_⟩ := EmptyLaunch093.service m w go home
  have zero : writerAt 2 v.1.2 = TwoWaysGrid.zeroJ := by rw [withPacket]; decide_cbv
  obtain ⟨flight,stopped,refused⟩ := FixedControls093.zeroStops (x:=v) zero
  refine ⟨go,pre,sign.trans other.symm,number,?_,quiet,?_,live,zero,flight,stopped,
    (prediction m w go home).2.2,?_⟩
  · rw [field,withPacket]; decide +kernel
  · rw [withPacket]; decide +kernel
  · rintro ⟨⟨t,whole⟩,_⟩
    obtain ⟨s,before,after⟩ := (executes_append step w sameWord.val.2 b t).mp whole
    have eq := (Seeker.Pair083.reached83 _ before).symm.trans (Seeker.Pair083.reached83 _ pre)
    change s = v at eq
    rw [eq] at after
    exact refused ⟨t,after⟩

end Astra.EmptyOffer093
