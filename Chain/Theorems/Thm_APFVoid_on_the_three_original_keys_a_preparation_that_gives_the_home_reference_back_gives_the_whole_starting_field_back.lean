/-
name: APFVoid_on_the_three_original_keys_a_preparation_that_gives_the_home_reference_back_gives_the_whole_starting_field_back
title: On the three original keys, a preparation that gives the home reference back gives the whole starting field back
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A tick makes real plus imaginary part even in every entry; turns and allowed writes keep it so. The reference is odd.
 2. So any executed word on the three keys that has the original home joint at the end has the starting field at the end.
 3. The same holds if only the reference, followed apart through the word, is back at home.
note: The 093 trial as supplied: its fields, its joint grammar and its original service. A calibrated instrument, and no input is replaced. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheParityOfTheFourEntriesOfAJointAndTheCasesAFieldCanBeInBeforeTheWriter
import Theorems.Thm_APFVoid_exactly_one_of_eight_offers_runs_from_the_one_packet_field_and_the_held_phase_reaches_the_second_port_and_the_writer_at_three_epsilon
import Definitions.Def_APFVoid_TheHeldModulatorSentThroughTheSecondPortOfWriter093ItsFlightItsGateItsWordsAndItsMeasuredReadings

set_option autoImplicit false

namespace Astra.FixedReference093

open APFPaper1.Continuation APFOne APFPaper6 APFPaper6.TurnRule3

open APFPaper6.TwoWays (Joint2)

open APFPaper6.TwoWaysGrid (JField zeroJ swapJ gainPair tickFirst tickSecond madePairF)

open APFOne.OccupiedFlight (charge)

open APFOne.TicksBeforePair (site)

open Seeker.Dispatch (keys Room)

open Seeker.Phase126 (Valid axis gather)

open Seeker.Ports093 (port93)

open Astra.PortFlight093 (seed)

open Astra.PortDelivery093 (start)

local instance (d : ℤ) (j : Joint2) : Decidable (corners d j) := by unfold corners; infer_instance

local instance (b : Bool) (j : Joint2) : Decidable (axis b j) := by
  cases b <;> unfold axis <;> infer_instance

private theorem cornersTurn {j : Joint2} {d : ℤ} (h : corners d j) : corners d (turnJ j) := by
  obtain ⟨a,b,c,e⟩ := h
  simp only [corners,turnJ,turn_eq]
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem cornersSwap {j : Joint2} {d : ℤ} (h : corners d j) : corners d (swapJ j) :=
  ⟨h.1,h.2.2.1,h.2.1,h.2.2.2⟩

private theorem gatherEven {a b : Joint2} {d e : ℤ} (ha : corners d a) (hb : corners e b) :
    corners 0 (gather a.1 b.1,gather a.2 b.2) := by
  obtain ⟨a₁,a₂,a₃,a₄⟩ := ha
  obtain ⟨b₁,b₂,b₃,b₄⟩ := hb
  simp only [corners,gather,MarkWorld.relay]
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem ticks {F : JField} (h : uniform F) (k : Fin 3) :
    evenField (tickFirst k F) ∧ evenField (tickSecond k F) := by
  constructor
  · intro p q
    obtain ⟨_,ha⟩ := h (MarkGrid.behind k p) q
    obtain ⟨_,hb⟩ := h (MarkGrid.ahead k p) q
    exact cornersSwap (gatherEven (cornersSwap ha) (cornersSwap hb))
  · intro p q
    obtain ⟨_,ha⟩ := h p (MarkGrid.behind k q)
    obtain ⟨_,hb⟩ := h p (MarkGrid.ahead k q)
    exact gatherEven ha hb

private theorem rotateUniform {F : JField} (h : uniform F) (k : Fin 4) : uniform (rot k F) := by
  intro p q
  obtain ⟨d,j⟩ := h p q
  refine ⟨d,?_⟩
  fin_cases k
  · exact j
  · exact cornersTurn j
  · exact cornersTurn (cornersTurn j)
  · exact cornersTurn (cornersTurn (cornersTurn j))

private theorem nextRot (F : JField) (k : Fin 4) : turnField (rot k F) = rot (k+1) F := by
  funext p q
  fin_cases k
  · rfl
  · rfl
  · rfl
  · change turnJ (turnJ (turnJ (turnJ _))) = _
    change turnJ (turnJ (turnJ (turnJ (F p q)))) = F p q
    apply Prod.ext <;> apply Num4.ext <;> simp [turnJ,turn_eq]

private theorem evenWrite {F : JField} (h : evenField F) (p : V3) (s : Bool) :
    evenField (madePairF p s F) := by
  intro x y
  rcases h p p with ⟨a,b,c,d⟩
  by_cases atCell : x=p ∧ y=p
  · cases s <;> simp [madePairF,TwoWaysGrid.onlyAtJ,atCell,corners,gainPair,a,b,c,d]
  · simp [madePairF,TwoWaysGrid.onlyAtJ,atCell,corners,zeroJ]

private theorem gradeWrite {F : JField} (h : F site site = home) (k : Fin 4) :
    ∃ t, Valid t (madePairF site false (rot k F)) := by
  have atHome : rot k F site site = turnJ^[k.val] home := congrArg (turnJ^[k.val]) h
  rw [madePairF,atHome]
  fin_cases k
  · exact ⟨2,Seeker.Phase126.single _ _ _ _ (by decide +kernel)⟩
  · exact ⟨0,Seeker.Phase126.single _ _ _ _ (by decide +kernel)⟩
  · exact ⟨2,Seeker.Phase126.single _ _ _ _ (by decide +kernel)⟩
  · exact ⟨0,Seeker.Phase126.single _ _ _ _ (by decide +kernel)⟩

private theorem onlyGrid (r : TiedGrid.Rc) :
    inlE gTwo r ∈ keys ↔ r = TiedGrid.pairRec (0,0) site false := by
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  simp [inlE,inrE]

private theorem fragment {g h : Ctx} (f : Fr g h) (x z : St g) {B A : JField}
    (u : uniform B) (homeB : B site site = home) (fee : keptFrag gTwo g h f ⊆ keys)
    (d : casesFor B x.1.2 A z.1.2) : casesFor B (act f x).1.2 A (act f z).1.2 := by
  rcases d with rotCase | he | ⟨t,hv⟩
  · obtain ⟨k,hk,hz⟩ := rotCase
    cases f with
    | marks => exact Or.inl ⟨k,hk,hz⟩
    | knockBoth => exact Or.inl ⟨_,(congrArg turnField hk).trans (nextRot B k),
        (congrArg turnField hz).trans (nextRot A k)⟩
    | @grid c _ m op =>
      cases op with
      | tick1 => exact Or.inr (Or.inl ((ticks (hk ▸ rotateUniform u k) _).1))
      | tick2 => exact Or.inr (Or.inl ((ticks (hk ▸ rotateUniform u k) _).2))
      | rd | rdPair => exact Or.inl ⟨k,hk,hz⟩
      | mk way p s =>
        have e := (onlyGrid (TiedGrid.wayRec way c p s)).1
          (fee (Finset.mem_map_of_mem _ (Finset.mem_singleton_self _)))
        cases e
      | mkPair p s =>
        have e := (onlyGrid (TiedGrid.pairRec c p s)).1
          (fee (Finset.mem_map_of_mem _ (Finset.mem_singleton_self _)))
        obtain ⟨i,j⟩ := c
        simp only [TiedGrid.pairRec,Sum.inr.injEq,Prod.mk.injEq] at e
        obtain ⟨rfl,rfl,rfl,rfl⟩ := e
        apply Or.inr
        apply Or.inr
        change ∃ t, Valid t (madePairF site false x.1.2)
        rw [hk]; exact gradeWrite homeB k
  · have hu : uniform x.1.2 := fun p q => ⟨0,he p q⟩
    apply Or.inr
    apply Or.inl
    cases f with
    | marks => exact he
    | knockBoth => exact fun p q => cornersTurn (he p q)
    | @grid c _ m op =>
      cases op with
      | rd | rdPair => exact he
      | tick1 => exact (ticks hu _).1
      | tick2 => exact (ticks hu _).2
      | mk way p s =>
        have e := (onlyGrid (TiedGrid.wayRec way c p s)).1
          (fee (Finset.mem_map_of_mem _ (Finset.mem_singleton_self _)))
        cases e
      | mkPair p s => exact evenWrite he p s
  · exact Or.inr (Or.inr (Seeker.Phase126.fragment f x hv))

theorem along {g h : Ctx} (w : Word Fr g h) (x z : St g) {B A : JField}
    (u : uniform B) (homeB : B site site = home) (fee : charge w ⊆ keys)
    (initial : casesFor B x.1.2 A z.1.2) :
    casesFor B (FieldContinuation.terminal w x).1.2 A (FieldContinuation.terminal w z).1.2 := by
  induction w with
  | nil => exact initial
  | cons f tail ih =>
    exact ih (act f x) (act f z) (Finset.Subset.trans Finset.subset_union_right fee)
      (fragment f x z u homeB (Finset.Subset.trans Finset.subset_union_left fee) initial)

theorem fixed {B F A G : JField} (base : B site site = home) (atHome : F site site = home)
    (h : casesFor B F A G) : F = B ∧ G = A := by
  rcases h with ⟨k,rfl,rfl⟩ | ev | ⟨t,grade⟩
  · change turnJ^[k.val] (B site site) = home at atHome
    rw [base] at atHome
    have only : ∀ k : Fin 4, turnJ^[k.val] home = home → k = 0 := by decide +kernel
    rw [only k atHome]; exact ⟨rfl,rfl⟩
  · have e := ev site site
    rw [atHome] at e
    exact absurd e (by decide +kernel)
  · have g := grade site site
    rw [atHome] at g
    exact absurd g ((show ∀ b : Bool, ¬ axis b home by decide +kernel) _)

theorem seedHome : seed site site = home := by decide +kernel

theorem seedUniform : uniform seed := by
  intro p q
  by_cases homeCell : p=site ∧ q=site
  · obtain ⟨rfl,rfl⟩ := homeCell
    exact ⟨1,seedHome ▸ (by decide +kernel : corners 1 home)⟩
  by_cases leftCell : p=site ∧ q=port93 false
  · obtain ⟨rfl,rfl⟩ := leftCell
    exact ⟨0,Astra.PortFlight093.initial.2 ▸ (by decide +kernel)⟩
  have off : ¬ (p=site ∧ (q=site ∨ q=port93 false)) := by tauto
  rw [Astra.PortDelivery093.noHiddenPacket p q off]
  exact ⟨0,by decide +kernel⟩

/-- Even an early paid write is allowed. Retaining the exact original home record at a
    preparation cut forces the entire field to be the single-packet starting field. -/
theorem intact {g : Ctx} (m : Seeker.Contact.Memory) (w : Word Fr gTwo g) {y : St g}
    (fee : charge w ⊆ keys) (go : Executes step w (start m) y)
    (ref : y.1.2 site site = home) : y.1.2 = seed := by
  have h := along w (start m) (start m) (A := seed) seedUniform seedHome fee (Or.inl ⟨0,rfl,rfl⟩)
  rw [Seeker.Pair083.reached83 w go] at h
  exact (fixed seedHome ref h).1

/-- The same obstruction holds if only the original reference summand is required
    to return unchanged at home. Its trajectory is evaluated along the actual word. -/
theorem fixedSummand {g : Ctx} (m : Seeker.Contact.Memory) (w : Word Fr gTwo g) {y : St g}
    (fee : charge w ⊆ keys) (go : Executes step w (start m) y)
    (ref : (FieldContinuation.terminal w (FirstPairRecord.start site false m)).1.2 site site = home) :
    y.1.2 = seed := by
  let R := Seeker.Coupling.source false
  have base : R site site = home := by decide +kernel
  have uni : uniform R := by
    intro p q
    change ∃ d, corners d (TwoWaysGrid.onlyAtJ site site home p q)
    by_cases c : p=site ∧ q=site
    · rw [TwoWaysGrid.onlyAtJ,if_pos c]; exact ⟨1,by decide +kernel⟩
    · rw [TwoWaysGrid.onlyAtJ,if_neg c]; exact ⟨0,by decide +kernel⟩
  have h := along w (FirstPairRecord.start site false m) (start m) (A := seed) uni base fee
    (Or.inl ⟨0,rfl,rfl⟩)
  rw [Seeker.Pair083.reached83 w go] at h
  exact (fixed base ref h).2

end Astra.FixedReference093
