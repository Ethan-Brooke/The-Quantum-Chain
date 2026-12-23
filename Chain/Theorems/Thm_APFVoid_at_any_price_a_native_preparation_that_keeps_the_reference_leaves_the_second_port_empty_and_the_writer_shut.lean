/-
name: APFVoid_at_any_price_a_native_preparation_that_keeps_the_reference_leaves_the_second_port_empty_and_the_writer_shut
title: At any price, a native preparation that keeps the reference leaves the second port empty and the writer shut
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. For every finite native word from the 093 start, with any addresses and any length: if the home joint is back, or the
    reference followed apart is, the whole field is the starting field.
 2. The second port is then empty, and the writer's guard fails after its six ticks. The case of five epsilon is one instance.
note: So no signed second packet can be had by words of this grammar from this start with the reference fixed. It takes a source or an operation from outside them. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheTwoKindsOfFieldAWordCanReachBeforeTheWriter
import Theorems.Thm_APFVoid_one_or_two_such_products_are_never_the_original_home_joint

set_option autoImplicit false

namespace Astra.FiveTrials093

open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne

open TwoWaysGrid (JField zeroJ)

open APFOne.TicksBeforePair (site)

open APFOne.TurnWriter (writer)

open APFOne.OccupiedFlight (charge)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Lineage091 (atSix91)

open Seeker.Ports093 (port93)

open Seeker.Derivation (sameWord)

open Astra.PortFlight093 Astra.PortDelivery093 Astra.FixedReference093

open Astra.FiveMasks093 (masked)

private theorem advance {g h : Ctx} (f : Fr g h) (x z : St g) {B A : JField}
    (uni : uniform B) (base : B site site = home) (prior : alternatives B x.1.2 A z.1.2) :
    alternatives B (act f x).1.2 A (act f z).1.2 := by
  have paid {k : Ctx} (op : Fr g k) (old : casesFor B x.1.2 A z.1.2)
      (fee : charge (Word.single op) ⊆ keys) :
      casesFor B (act op x).1.2 A (act op z).1.2 :=
    FixedReference093.along (Word.single op) x z uni base fee old
  cases f with
  | marks => exact prior
  | knockBoth =>
    rcases prior with old | mask
    · exact Or.inl (paid _ old Seeker.Past245.spinCost)
    · exact Or.inr (FiveMasks093.turn mask)
  | grid _ op =>
    cases op with
    | rd | rdPair => exact prior
    | mk w p s => exact Or.inr (FiveMasks093.way w p s _)
    | mkPair p s => exact Or.inr (FiveMasks093.pair p s _)
    | tick1 =>
      rcases prior with old | mask
      · apply Or.inl; apply paid _ old
        simp [charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf]
      · exact Or.inr (FiveMasks093.first _ mask)
    | tick2 =>
      rcases prior with old | mask
      · apply Or.inl; apply paid _ old
        simp [charge,Word.single,keptByFragments,keptFrag,TiedGrid.kf]
      · exact Or.inr (FiveMasks093.second _ mask)

private theorem along {g h : Ctx} (w : Word Fr g h) (x z : St g) {B A : JField}
    (uni : uniform B) (base : B site site = home) (prior : alternatives B x.1.2 A z.1.2) :
    alternatives B (FieldContinuation.terminal w x).1.2 A (FieldContinuation.terminal w z).1.2 := by
  induction w with
  | nil => exact prior
  | cons f tail ih => exact ih _ _ (advance f x z uni base prior)

private theorem recover {B F A G : JField} (base : B site site = home) (ref : F site site = home)
    (h : alternatives B F A G) : F = B ∧ G = A :=
  h.elim (FixedReference093.fixed base ref) (fun m => (FiveHome093.excludes m ref).elim)

/-- No word length or distinct-address restriction. The shadow is propagated
    through the actual word and never has to pass a guard on its own. -/
theorem intact (m : Memory) (w : LocalWord) {y : Room} (go : Executes step w (start m) y)
    (ref : FixedTrials093.retained m w y) : y.1.2 = seed := by
  rcases ref with real | shadow
  · have h := along w (start m) (start m) (A := seed) seedUniform seedHome (Or.inl (Or.inl ⟨0,rfl,rfl⟩))
    rw [Seeker.Pair083.reached83 w go] at h
    exact (recover seedHome real h).1
  · let R := Seeker.Coupling.source false
    have bh : R site site = home := by decide +kernel
    have uniformR : uniform R := by
      intro p q; by_cases e : p=site ∧ q=site
      · obtain ⟨rfl,rfl⟩ := e; rw [bh]; exact ⟨1,by unfold corners; decide +kernel⟩
      · change ∃ d,corners d (TwoWaysGrid.onlyAtJ site site home p q)
        rw [TwoWaysGrid.onlyAtJ,if_neg e]; exact ⟨0,by unfold corners; decide +kernel⟩
    have h := along w (FirstPairRecord.start site false m) (start m) (A := seed) uniformR bh
      (Or.inl (Or.inl ⟨0,rfl,rfl⟩))
    rw [Seeker.Pair083.reached83 w go] at h
    exact (recover bh shadow h).2

theorem outcomes (m : Memory) (w : LocalWord) {y : Room} (go : Executes step w (start m) y)
    (ref : FixedTrials093.retained m w y) :
    y.1.2 site (port93 false) = (⟨0,0,4,0⟩,⟨-4,0,0,0⟩) ∧ y.1.2 site (port93 true) = zeroJ ∧
    writerAt 2 y.1.2 = zeroJ ∧ Executes step Seeker.Coupling.motion y (atSix91 y) ∧
    ¬ runs (writer site) (atSix91 y) ∧ ¬ ∃ z, Executes step sameWord.val.2 y z := by
  have eq := intact m w go ref
  have z := (congrArg (writerAt 2) eq).trans immediate
  exact ⟨(congrArg (fun F => F site (port93 false)) eq).trans initial.2,
    (congrArg (fun F => F site (port93 true)) eq).trans initial.1,z,FixedControls093.zeroStops z⟩

/-- The exact five-epsilon question, as an instance of the unrestricted result. -/
theorem atFive (m : Memory) (ε : NNReal) :
    ¬ ∃ (w : LocalWord) (y z : Room), Executes step w (start m) y ∧
      FixedTrials093.retained m w y ∧ Seeker.Price086.bill86 ε (w.append sameWord.val.2) = 5*ε ∧
      y.1.2 site (port93 true) ≠ zeroJ ∧ Executes step sameWord.val.2 y z := by
  rintro ⟨w,y,z,go,ref,_,port,_⟩
  exact port (outcomes m w go ref).2.1

end Astra.FiveTrials093
