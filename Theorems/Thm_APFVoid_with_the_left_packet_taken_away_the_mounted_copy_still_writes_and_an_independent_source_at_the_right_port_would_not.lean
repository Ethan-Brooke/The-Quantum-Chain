/-
name: APFVoid_with_the_left_packet_taken_away_the_mounted_copy_still_writes_and_an_independent_source_at_the_right_port_would_not
title: With the left packet taken away the mounted copy still writes, and an independent source at the right port would not
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A map that adds the calculated packet at the right port gives the same whole field as the mounted inlet at all four settings.
 2. With the left packet removed and dial 0: the mounted inlet leads to -4 at the writer, which runs; the independent map leads to
    nought, and the writer stays shut.
 3. A device that sees only the right port answers alike with and without the left packet, at fixed controls.
note: So the two proposals can be told apart. The independent source is a candidate map with no native run shown. The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_ACandidateThatAddsTheCalculatedPacketAtTheRightPort
import Theorems.Thm_APFVoid_the_same_word_shows_the_signed_contacts_on_every_starting_field_and_a_reading_that_goes_with_the_quarter_turn_cannot_blank_the_off_settings
import Definitions.Def_APFVoid_TheSettingWordWithItsContactsShownOnAnyStartingField

set_option autoImplicit false

set_option cbv.warning false

namespace Astra.SecondPort093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TicksBeforePair (site)

open TwoWaysGrid (JField zeroJ)

open WriterBoundary (addField)

open PortFlight093 (packet seed writerAt)

open Seeker.Ports093 (port93)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Frame194 (reading)

open Seeker.Derivation (sameWord)

open PortDelivery093 (start finish)

open InletRelay093 (Setting amplitude goalField route)

open InletControl093 (setting)

open SecondDisplay093 (signed)

open SecondControl093 (launch openWord expose)

open OccupiedFlight (charge charge_append)

theorem difference (v : Num4) (A B : JField) :
    inject v (addField A B) = addField A (inject v B) := by
  funext p q; apply Prod.ext <;> apply Num4.ext <;>
    simp [inject,addField,TwoWays.jadd,nadd,Int.add_assoc]

theorem offsite (v : Num4) (F : JField) {p q : V3} (h : ¬(p=site ∧ q=port93 true)) :
    inject v F p q = F p q := by
  apply Prod.ext <;> apply Num4.ext <;> simp [inject,addField,packet,CornerScalar.field,
    CornerScalar.joint,CornerScalar.num,TwoWays.cmul,TwoWaysGrid.onlyAtJ,h,zeroJ,TwoWays.jadd,nadd]

private theorem packetZero (b : Bool) (p q : V3) : packet b 0 p q = zeroJ := by
  apply Prod.ext <;> apply Num4.ext <;> simp [packet,CornerScalar.field,CornerScalar.joint,
    CornerScalar.num,TwoWays.cmul,zeroJ]

theorem original (v : Num4) (s : Setting) (h : signed v = amplitude s) :
    inject v seed = goalField s := by
  funext p q; apply Prod.ext <;> apply Num4.ext <;>
    simp [inject,seed,PortFlight093.signal,goalField,addField,TwoWays.jadd,nadd,h,packetZero,
      zeroJ,Int.add_assoc]

theorem blankPort (v : Num4) :
    RPort (inject v reference) =
      (⟨0,0,signed v,0⟩,⟨-signed v,0,0,0⟩) := by
  have zero : RPort reference = zeroJ := by decide +kernel
  change TwoWays.jadd (RPort reference) (packet true (signed v) site (port93 true)) = _
  rw [zero]
  apply Prod.ext <;> apply Num4.ext <;> simp [packet,CornerScalar.field,CornerScalar.joint,
    CornerScalar.num,TwoWays.cmul,TwoWays.singlet,TwoWaysGrid.onlyAtJ,zeroJ,TwoWays.jadd,nadd]

/-- Any right-port response depending only on that port's incoming joint gives the same
    response on the isolated reference and the one-packet launch, at fixed external controls. -/
theorem localBoundary (E : JField → JField)
    (localAt : ∀ A B, RPort A = RPort B → RPort (E A) = RPort (E B))
    (quiet : RPort (E reference) = zeroJ) : RPort (E seed) = zeroJ := by
  exact (localAt seed reference (by decide +kernel)).trans quiet

/-- Concrete original six-tick writer responses when only the left packet is removed. -/
theorem emptyLeft (k : Fin 4) (v : Num4) (h : signed v = amplitude (setting k)) :
    route (setting k) reference = reference ∧
    writerAt 2 (route (setting k) reference) = FixedControls093.kept (-4) ∧
    writerAt 2 (inject v reference) = FixedControls093.kept (amplitude (setting k)-4) := by
  have ref : route (setting k) reference = reference := InletRelay093.referenceField _
  rw [ref]
  refine ⟨rfl,by decide_cbv,?_⟩
  unfold inject; rw [h]; fin_cases k <;> decide_cbv

/-- Equal full 093 responses on the historical calibration; different actual fields,
    writer guards and services on the same calibrated modulator with the left packet removed. -/
theorem comparison (m : Memory) :
    ∃ n : Fin 4, ∀ k : Fin 4,
    let w := openWord n k
    let x := expose (launch m seed) n k
    let y := expose (launch m reference) n k
    Executes step w (start m) x ∧ Executes step w (launch m reference) y ∧
    charge w ⊆ keys ∧ x.1.2 = seed ∧ y.1.2 = reference ∧ reading x = reading y ∧
    inject (reading x) x.1.2 = route (setting k) seed ∧
    writerAt 2 (inject (reading x) x.1.2) = FixedControls093.kept (amplitude (setting k)) ∧
    writerAt 2 (inject (reading y) y.1.2) = FixedControls093.kept (amplitude (setting k)-4) ∧
    writerAt 2 (route (setting k) y.1.2) = FixedControls093.kept (-4) := by
  obtain ⟨n,h⟩ := SecondControl093.independent m
  refine ⟨n,?_⟩; intro k w x y
  obtain ⟨one,cost,g1,r1,_,amp1⟩ := h k seed
  obtain ⟨two,_,g2,r2,_,amp2⟩ := h k reference
  have a : x.1.2 = seed := congrArg Prod.snd g1
  have b : y.1.2 = reference := congrArg Prod.snd g2
  refine ⟨one,two,cost,a,b,r1.trans r2.symm,?_,?_,?_,?_⟩
  · rw [a,original _ _ amp1,InletRelay093.exactField]
  · rw [a,original _ _ amp1,← InletRelay093.exactField]; exact (InletRelay093.reads _).2.2
  · rw [b]; exact (emptyLeft k _ amp2).2.2
  · rw [b]; exact (emptyLeft k _ amp2).2.1

theorem differentService (m : Memory) :
    ∃ n : Fin 4, let w := openWord n 0
    let s := launch m reference
    let y := expose s n 0
    let z := accepted (inject (reading y) y.1.2) y
    Executes step w s y ∧
    Executes step (w.append sameWord.val.2) s (finish y) ∧
    charge (w.append sameWord.val.2) = keys ∧
    (∀ ε, Seeker.Price086.bill86 ε (w.append sameWord.val.2) = 3*ε) ∧
    (¬ runs (TurnWriter.writer site) (Seeker.Lineage091.atSix91 z)) ∧
    (¬ ∃ u, Executes step sameWord.val.2 z u) := by
  obtain ⟨n,h⟩ := comparison m
  obtain ⟨_,go,fee,_,bg,_,_,_,off,on⟩ := h 0
  let s := launch m reference
  let y := expose s n 0
  let w := openWord n 0
  have live : writerAt 2 y.1.2 ≠ zeroJ := by
    rw [show y.1.2 = reference from bg]
    decide_cbv
  have sv := PortDelivery093.service 3 (each_distinction_of_the_one_world_is_fixed_by_what_can_follow 3 (by norm_num)) y live
  have z : writerAt 2 (inject (reading y) y.1.2) = zeroJ := off
  have stopped := FixedControls093.zeroStops (x:=accepted (inject (reading y) y.1.2) y) z
  have price : charge (w.append sameWord.val.2) = keys := by
    change charge (w.append Seeker.Coupling.trial) = keys
    rw [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_right.mpr fee]
  exact ⟨n,go,(executes_append step _ _ _ _).mpr ⟨_,go,sv.1⟩,price,
    Seeker.Service097.priced97 _ price,stopped.2.1,stopped.2.2⟩

end Astra.SecondPort093
