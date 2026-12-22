/-
name: APFVoid_with_the_mounted_inlet_the_original_writer_and_keeper_run_on_both_signs_and_the_bill_is_five_just_when_the_inlet_adds_two_keys
title: With the mounted inlet the original writer and keeper run on both signs, and the bill is five just when the inlet adds two keys
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. One fixed instruction is added to the native words, driven by the display; nothing tells it the setting.
 2. The writer then writes 4 and -4 on the two active settings, with the full task, and stays shut on the others.
 3. The whole kept set is the three original keys with the inlet's. It is five exactly when the inlet adds two others.
 4. No old word does what the inlet does on this start.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_WordsWithOneMountedInletAddedAndTheirKeptKeys
import Theorems.Thm_APFVoid_one_calibration_from_any_memory_and_nought_to_three_knocks_of_the_first_ring_set_the_mounted_inlet
import Definitions.Def_APFVoid_TheSettingReadFromTheDisplayAndTheWordsThatShowIt

set_option autoImplicit false

namespace Astra.InletTrial093

open APFPaper1.Continuation APFPaper6 APFOne

open TurnWriter (writer)

open TicksBeforePair (site)

open OccupiedFlight (charge charge_append)

open TwoWaysGrid (zeroJ)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open Seeker.Lineage091 (atSix91)

open Seeker.Ports093 (port93)

open Astra.PortFlight093 Astra.PortDelivery093 Astra.PortSettings093

open Astra.InletRelay093 (Setting drive route goalField amplitude)

open Astra.InletControl093 (handoff command panel stage setting)

private theorem seq {g h k : Ctx} (w : Word Fr g h) (v : Word Op h k) (x : St g) (y : St k) :
    Executes stepX (nativeThen w v) x y ↔ ∃ z, Executes step w x z ∧ Executes stepX v z y := by
  induction w with
  | nil => simp [nativeThen,Executes]
  | cons f t ih =>
    change (∃ z,step _ _ f x z ∧ Executes stepX (nativeThen t v) z y) ↔
      ∃ u,(∃ z,step _ _ f x z ∧ Executes step t z u) ∧ Executes stepX v u y
    constructor
    · rintro ⟨z,go,rest⟩
      obtain ⟨u,ran,done⟩ := (ih v z).1 rest
      exact ⟨u,⟨z,go,ran⟩,done⟩
    · rintro ⟨u,⟨z,go,ran⟩,done⟩
      exact ⟨z,go,(ih v z).2 ⟨u,ran,done⟩⟩

private theorem nativeFee (D : Finset (Rec gTwo)) {g h k : Ctx}
    (w : Word Fr g h) (v : Word Op h k) :
    fee D (nativeThen w v) = charge w ∪ fee D v := by
  induction w with
  | nil => exact (Finset.empty_union _).symm
  | cons f t ih =>
    change _ ∪ fee D (nativeThen t v) = (_ ∪ charge t) ∪ _
    rw [ih,Finset.union_assoc]

theorem bill (D : Finset (Rec gTwo)) (w : LocalWord) (paid : charge w ⊆ keys) :
    fee D (finishWord w) = keys ∪ D := by
  rw [finishWord,nativeFee]
  change charge w ∪ (D ∪ fee D (nativeThen sameWord.val.2 (.nil _))) = _
  rw [nativeFee]
  change charge w ∪ (D ∪ (charge Seeker.Coupling.trial ∪ ∅)) = _
  rw [Seeker.Coupling.cost.2.1,Finset.union_empty,Finset.union_comm D keys,← Finset.union_assoc,
    Finset.union_eq_right.mpr paid]

/-- The actuator's record tariff is a parameter of this external model. -/
theorem fiveIff (D : Finset (Rec gTwo)) (w : LocalWord) (paid : charge w ⊆ keys) (ε : NNReal) (pos : 0<ε) :
    ε * ((fee D (finishWord w)).card : NNReal) = 5*ε ↔ (D \ keys).card = 2 := by
  rw [bill D w paid]
  have h := ServingMotion.exact_bill site
  change (keys.card : NNReal) = 3 at h
  have n : keys.card = 3 := by exact_mod_cast h
  have count : (keys ∪ D).card = 3+(D \ keys).card := by
    have eq := Finset.card_sdiff_of_subset (Finset.subset_union_left (s₂:=D) (s₁:=keys))
    have diff : (keys ∪ D) \ keys = D \ keys := by ext a; simp; tauto
    rw [diff,n] at eq; have le := Finset.card_le_card (Finset.subset_union_left (s₂:=D) (s₁:=keys))
    omega
  rw [count,mul_comm ε]
  constructor
  · intro eq
    have e := mul_right_cancel₀ pos.ne' eq
    exact Nat.add_left_cancel (show 3+(D \ keys).card=3+2 by exact_mod_cast e)
  · intro e; rw [e]; norm_num

private theorem serviceIff (x : Room) (s : Setting) (grid : x.1.2 = goalField s) (C : NNReal) (hr : Respects C) :
    (writerAt 2 x.1.2 = FixedControls093.kept (amplitude s)) ∧
    Executes step Seeker.Coupling.motion x (atSix91 x) ∧
    (runs (writer site) (atSix91 x) ↔ s ≠ .bypass) ∧
    (s ≠ .bypass → Executes step sameWord.val.2 x (finish x) ∧ Seeker.Return.satisfies C hr (finish x)) := by
  have val := (InletRelay093.reads s).2.2
  rw [InletRelay093.exactField,← grid] at val
  have ran : runs (writer site) (atSix91 x) ↔ s ≠ .bypass := by
    change writerAt 2 x.1.2 ≠ zeroJ ↔ _
    rw [val]; cases s <;> decide +kernel
  exact ⟨val,(Seeker.Lineage091.sixRuns91 _ _).1.mpr rfl,ran,fun h => service C hr x (ran.mpr h)⟩

/-- One common calibration, an actual native setting word, one proposed
    physical handoff, then the original six ticks, writer and keeper. -/
theorem experiment (C : NNReal) (hr : Respects C) (m : Memory) :
    ∃ n : Fin 4, ∀ k : Fin 4, let w := (tune n).append (stage k)
      let y := panel k (tuned n (start m))
      let z := handoff y
      Executes step w (start m) y ∧ y.1 = (start m).1 ∧ command y = setting k ∧
      z.1.2 = goalField (setting k) ∧ writerAt 2 z.1.2 = FixedControls093.kept (amplitude (setting k)) ∧
      Executes step Seeker.Coupling.motion z (atSix91 z) ∧
      (runs (writer site) (atSix91 z) ↔ setting k ≠ .bypass) ∧
      ((∃ t, Executes stepX (finishWord w) (start m) t) ↔ setting k ≠ .bypass) ∧
      (setting k ≠ .bypass → Executes stepX (finishWord w) (start m) (finish z) ∧
        Seeker.Return.satisfies C hr (finish z)) ∧
      (∀ D, fee D (finishWord w) = keys ∪ D) := by
  obtain ⟨n,control⟩ := InletControl093.controls m
  refine ⟨n,?_⟩; intro k w y z
  obtain ⟨go,paid,g,tag⟩ := control k
  have grd : z.1.2 = goalField (setting k) := by
    change route (command y) y.1.2 = _
    rw [tag,show y.1.2=seed from congrArg Prod.snd g,InletRelay093.exactField]
  obtain ⟨val,motion,gate,svc⟩ := serviceIff z _ grd C hr
  have full (h : setting k ≠ .bypass) : Executes stepX (finishWord w) (start m) (finish z) :=
    (seq ..).2 ⟨y,go,z,rfl,(seq ..).2 ⟨_,(svc h).1,rfl⟩⟩
  refine ⟨go,g,tag,grd,val,motion,gate,⟨?_,fun h => ⟨_,full h⟩⟩,
    fun h => ⟨full h,(svc h).2⟩,fun D => bill D w paid⟩
  rintro ⟨t,done⟩ bypass
  obtain ⟨u,pre,v,act,rest⟩ := (seq ..).1 done
  obtain rfl : u = y := (Seeker.Pair083.reached83 w pre).symm.trans (Seeker.Pair083.reached83 w go)
  have eq : v = z := act
  obtain ⟨j,old,_⟩ := (seq ..).1 rest
  have zero : writerAt 2 z.1.2 = zeroJ := by rw [val,bypass]; rfl
  exact (FixedControls093.zeroStops zero).2.2 ⟨_,eq ▸ old⟩

/-- No old word realizes the non-bypass handoff on this input. -/
theorem newPhysicalDuty (m : Memory) (s : Setting) (on : s ≠ .bypass) :
    ¬ ∃ (w : LocalWord) (y : Room), Executes step w (start m) y ∧ y.1.2 = goalField s := by
  rintro ⟨w,y,go,g⟩
  have ref : FixedTrials093.retained m w y := Or.inl (by
    rw [g,← InletRelay093.exactField,InletRelay093.sameReference,FixedReference093.seedHome])
  have no := (FiveTrials093.outcomes m w go ref).2.1
  have r := (InletRelay093.reads s).1
  rw [InletRelay093.exactField,← g,no] at r
  cases s <;> simp_all [zeroJ,amplitude]

end Astra.InletTrial093
