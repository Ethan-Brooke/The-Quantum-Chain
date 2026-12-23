/-
name: APFVoid_with_both_lane_contacts_a_terminal_word_costs_five_and_its_new_addresses_and_no_price_buys_the_sign_there
title: With both lane contacts, a terminal word costs five and its new addresses, and no price buys the sign there
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, Closet astra/01a27746/occupant_multiplicity_097/port_delivery_093, 21 December 2026; research, carried under record 196.
 Definitions are placed apart from theorems; a definition's "private" is dropped for that, and raised compute limits,
 not needed, are dropped. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. A terminal word that uses a set of native addresses makes the whole count five and those not already kept.
 2. One calibration serves both signs from any memory, and the home reread costs nothing new: five epsilon.
 3. At any capacity a word that reads no mark is allowed on both signs or on neither.
note: The inlet is mounted from outside: its spatial connections are assumed, and an old native word cannot supply them (FiveTrials093). A conditional apparatus, not a new input. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWholeKeptSetWithATerminalWordAndAnOfferPaidInsideACapacity
import Theorems.Thm_APFVoid_after_the_keeper_the_two_signed_fields_are_each_others_reverse_and_no_native_word_that_reads_no_mark_tells_them_apart
import Definitions.Def_APFVoid_TheRoomsBeforeAndAfterTheWriterAMemoryReplacedAndWordsThatReadNoMark

set_option autoImplicit false

namespace Astra.KeeperBill093

open APFPaper1.Continuation APFPaper6 APFOne

open TicksBeforePair (site)

open OccupiedFlight (charge charge_append)

open Seeker.Contact (Memory)

open Seeker.Dispatch (Room keys)

open Seeker.Trial150 (LocalWord)

open Seeker.Derivation (sameWord)

open Seeker.TwoHomes145 (readHome)

open PortDelivery093 (start finish)

open InletControl093 (stage panel command setting handoff)

open InletRecords093 (ledger oldKey meters LedgerKey)

open KeptSign093

theorem counted {g : Ctx} (w : LocalWord) (u : Word Fr gTwo g) (h : charge w ⊆ keys) :
    spent w u = (keys ∪ charge u).map oldKey ∪ meters ∧
    (spent w u).card = 5 + (charge u \ keys).card := by
  have old : charge (w.append sameWord.val.2) = keys := by
    change charge (w.append Seeker.Coupling.trial) = keys
    rw [charge_append,Seeker.Coupling.cost.2.1,Finset.union_eq_right.mpr h]
  have setEq : spent w u = (keys ∪ charge u).map oldKey ∪ meters := by
    rw [spent,ledger,old,Finset.map_union]; ac_rfl
  have dis : Disjoint ((keys ∪ charge u).map oldKey) meters := by
    rw [InletRecords093.contacts,Finset.disjoint_left]
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    simp [oldKey]
  have lanes : meters.card = 2 := by rw [InletRecords093.contacts]; decide +kernel
  have three := ServingMotion.exact_bill site
  change (keys.card : NNReal) = 3 at three
  have size : keys.card = 3 := by exact_mod_cast three
  have diff : (keys ∪ charge u) \ keys = charge u \ keys := by ext k; simp; tauto
  have le := Finset.card_le_card (Finset.subset_union_left (s₁:=keys) (s₂:=charge u))
  have sub := Finset.card_sdiff_of_subset (Finset.subset_union_left (s₁:=keys) (s₂:=charge u))
  rw [diff] at sub
  refine ⟨setEq,?_⟩
  rw [setEq,Finset.card_union_of_disjoint dis,Finset.card_map,lanes]
  omega

theorem nativeCheck (x : Room) : Executes step (readHome site) (finish x) (finish x) := by
  apply Seeker.TwoHomes145.reread
  change Function.update x.1.1 (TurnWriter.pairKey site) true (TurnWriter.pairKey site) = true
  exact Function.update_self ..

theorem reused : charge (readHome site) ⊆ keys := by
  have old := Seeker.Write259.oldKey
  change ({Sum.inl (TurnWriter.pairKey site)} : Finset (Rec gTwo)) ⊆ keys
  exact Finset.singleton_subset_iff.mpr old

theorem rereadPrice (w : LocalWord) (h : charge w ⊆ keys) :
    (spent w (readHome site)).card = 5 ∧
    ∀ ε : NNReal, ε * ((spent w (readHome site)).card : NNReal) = 5*ε := by
  have n := (counted w (readHome site) h).2
  rw [Finset.sdiff_eq_empty_iff_subset.mpr reused] at n
  refine ⟨n,fun ε => ?_⟩
  rw [show (spent w (readHome site)).card = 5 from n]
  norm_num; ring

theorem both (m : Memory) (C : NNReal) (hr : Respects C) :
    ∃ n : Fin 4, prepared m n 0 ∧ prepared m n 2 := by
  obtain ⟨n,cal⟩ := InletControl093.controls m
  have active (k : Fin 4) (on : setting k ≠ .bypass) : prepared m n k := by
    obtain ⟨go,fee,grid,cmd⟩ := cal k
    let y := controlRoom m n k
    let z := entered m n k
    have field : z.1.2 = InletRelay093.goalField (setting k) := by
      change InletRelay093.route (command _) _ = _
      rw [show command (controlRoom m n k) = setting k from cmd,
        show (controlRoom m n k).1.2=PortFlight093.seed from congrArg Prod.snd grid,
        InletRelay093.exactField]
    have value := (InletRelay093.reads (setting k)).2.2
    rw [InletRelay093.exactField,← field] at value
    have live : PortFlight093.writerAt 2 z.1.2 ≠ TwoWaysGrid.zeroJ := by
      rw [value]; generalize setting k = s at on ⊢
      cases s <;> first | contradiction | decide +kernel
    have sv := PortDelivery093.service C hr z live
    have lift {a b c : Ctx} (v : Word Fr a b) (tail : Word InletTrial093.Op b c)
        (x : St a) (t : St b) (endRoom : St c) (a1 : Executes step v x t)
        (a2 : Executes InletTrial093.stepX tail t endRoom) :
        Executes InletTrial093.stepX (InletTrial093.nativeThen v tail) x endRoom := by
      induction v with
      | nil => change x = t at a1; cases a1; exact a2
      | cons f w ih =>
        obtain ⟨cut,head,rest⟩ := a1
        exact ⟨cut,head,ih tail cut t rest a2⟩
    have book := congrArg (fun grid : TiedGrid.St => grid.1) grid
    refine ⟨fee,?_,book,value,?_,cmd⟩
    · apply lift _ _ _ _ _ go
      exact ⟨z,rfl,lift _ _ _ _ _ sv.1 rfl⟩
    · intro i
      exact congrArg (fun F => InletRecords093.after F i) (congrArg Prod.snd grid)
  exact ⟨n,active 0 (by decide +kernel),active 2 (by decide +kernel)⟩

theorem terminal (m : Memory) (C : NNReal) (hr : Respects C) :
    ∃ n : Fin 4, prepared m n 0 ∧ prepared m n 2 ∧
      (∀ {g : Ctx} (u : Word Fr gTwo g) (K : ℕ), noMarkReads u →
        (paidOffer K (settingWord n 2) u (exitRoom m n 2) ↔
         paidOffer K (settingWord n 0) u (exitRoom m n 0))) ∧
      (∀ {g : Ctx} (u : Word Fr gTwo g) (mem : Memory),
        possible u (withMemory (exitRoom m n 2) mem) ↔ possible u (withMemory (exitRoom m n 0) mem)) ∧
      (∀ k : Fin 4, k=0 ∨ k=2 →
        Executes step (readHome site) (exitRoom m n k) (exitRoom m n k) ∧
        ∀ ε : NNReal, ε * ((spent (settingWord n k) (readHome site)).card : NNReal) = 5*ε) := by
  obtain ⟨n,p,q⟩ := both m C hr
  have op := oppositeGrid _ _ (p.2.2.1.trans q.2.2.1.symm) p.2.2.2.1 q.2.2.2.1
  refine ⟨n,p,q,?_,fun u mem => sameAtMemory u _ _ op mem,?_⟩
  · intro g u K ok
    change (_ ∧ _ ≤ K) ↔ (_ ∧ _ ≤ K)
    rw [(counted _ u q.1).2,(counted _ u p.1).2]
    exact and_congr_left fun _ => noReader u _ _ op ok
  · intro k hk
    rcases hk with rfl | rfl
    · exact ⟨nativeCheck _,(rereadPrice _ p.1).2⟩
    · exact ⟨nativeCheck _,(rereadPrice _ q.1).2⟩

end Astra.KeeperBill093
