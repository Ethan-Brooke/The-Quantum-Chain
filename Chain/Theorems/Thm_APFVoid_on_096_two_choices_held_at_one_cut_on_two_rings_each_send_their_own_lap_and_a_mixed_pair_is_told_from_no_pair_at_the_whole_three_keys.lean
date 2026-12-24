/-
name: APFVoid_on_096_two_choices_held_at_one_cut_on_two_rings_each_send_their_own_lap_and_a_mixed_pair_is_told_from_no_pair_at_the_whole_three_keys
title: On 096, two choices held at one cut on two rings each send their own lap, and a mixed pair is told from no pair at the whole three keys
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, two held routes, Closet void/held-route-counts-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. bothHeld, original: from one common room any two phases can be held on the two rings at once, before either moves.
 2. selects, which: of four offers exactly the one that fits both runs.
 3. allTests: after it every paid future is that of the two laps in a row, and the two mixed pairs have one and the same.
 4. pairVersusOmission: at the whole three keys the mixed pair refuses a question that leaving both out allows.
note: So two opposite choices held side by side do not cancel on this service. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoChoicesHeldOnTwoRingsOf096AndTheOfferThatFitsBoth
import Theorems.Thm_APFVoid_on_096_a_held_phase_picks_the_route_of_each_slot_and_any_history_of_routes_picked_so_has_the_paid_futures_of_its_counts
import Definitions.Def_APFVoid_ASlotOn096WhoseRouteIsPickedByAHeldPhase

set_option autoImplicit false

noncomputable section

namespace Astra.SideBySideRoutes096

open APFPaper1.Continuation APFOne LawsOfForm

open APFMark.Inside (Wire twoModulators drawCell runWire)

open OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Astra.EmissionMultiplicity (W kept source)

open Astra.HeldRoute096 (phase clean)

open Astra.TwoRouteCounts096 (block advance aCount bCount room)

open Seeker.Frame194 (paired)

open Seeker.Prepare150 (knocks reached atPhase)

open Astra.PortGate093 (flag literal)

open Seeker.Interface149 (eight)

private theorem unchanged (n : ℕ) (s : Room) (k : Fin 2) :
    (reached k n s).1 = s.1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Seeker.Knock132.gridFixed _ _).trans ih

private theorem untouched (n : ℕ) (s : Room) (k j : Fin 2) (ne : j ≠ k) :
    Seeker.Domain089.context89 (reached k n s).2 j = Seeker.Domain089.context89 s.2 j := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Seeker.Frame194.keepOther _ j k ne).trans ih

theorem bothHeld (s : Room) (initial : paired s (1,0)) (a b : Bool) :
    Executes step (settings a b) s (setRoom a b s) ∧ charge (settings a b) ⊆ keys ∧
    (setRoom a b s).1 = s.1 ∧ paired (setRoom a b s) (phase a,phase b) := by
  let t := reached 0 (leftN a) s
  have left : atPhase 0 t (phase a) := by
    have g := Seeker.Prepare150.go 0 s 1 initial.1 (leftN a)
    cases a <;> exact g
  have right : atPhase 1 t 0 := (untouched (leftN a) s 0 1 (by decide)).trans initial.2
  refine ⟨(executes_append step _ _ _ _).mpr ⟨_,Seeker.Prepare150.runs _ _ _,Seeker.Prepare150.runs _ _ _⟩,
    by rw [settings,charge_append]; exact Finset.union_subset (Seeker.Prepare150.cost _ _) (Seeker.Prepare150.cost _ _),
    (unchanged _ t 1).trans (unchanged _ s 0),
    (untouched (rightN b) t 1 0 (by decide)).trans left,?_⟩
  have g := Seeker.Prepare150.go 1 t 0 right (rightN b)
  cases b <;> exact g

private theorem guardIff (a b : Bool) (s t : Room) :
    Executes step (guardWord a b) s t ↔ flag (question a b) s = true ∧ t = marked a b s := by
  constructor
  · rintro ⟨_,⟨_,rfl⟩,_,⟨h,rfl⟩,rfl⟩; exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩; exact ⟨_,⟨trivial,rfl⟩,_,⟨h,rfl⟩,rfl⟩

theorem selects (s : Room) (a b : Bool) (held : paired s (phase a,phase b)) (x y : Bool) :
    flag (question x y) s = true ↔ x=a ∧ y=b := by
  have bit (k : Fin 2) : flag (pin k) s = eight (if k=0 then phase a else phase b) 3 := by
    have raw := Seeker.Timed150.rawGate k 3 s
    have h : Seeker.Domain089.context89 s.2 k =
      (Seeker.Interface149.input (if k=0 then phase a else phase b),
        eight (if k=0 then phase a else phase b)) := by fin_cases k; exact held.1; exact held.2
    have val := raw.trans (congrFun (congrArg Prod.snd h) 3)
    fin_cases k <;> exact val
  have eq (k : Fin 2) (v : Bool) :
      flag (equalsBit k v) s = (flag (pin k) s == eight (phase v) 3) := by
    unfold flag equalsBit; rw [Seeker.Drive197.eqValue]
    cases eight (phase v) 3 <;> rfl
  have conj : flag (question x y) s = (flag (equalsBit 0 x) s && flag (equalsBit 1 y) s) := by
    change (!((!(flag (equalsBit 0 x) s)) || (!(flag (equalsBit 1 y) s)))) = _
    cases flag (equalsBit 0 x) s <;> cases flag (equalsBit 1 y) s <;> rfl
  rw [conj,eq,eq,bit,bit]
  cases a <;> cases b <;> cases x <;> cases y <;> decide +kernel

private theorem accepted (s : Room) (x y : Bool) (h : flag (question x y) s = true) :
    Executes step (offer x y) s (advance y (advance x (s.1,kept.2))) := by
  refine (executes_append step _ _ _ _).mpr ⟨_,
    (executes_append step _ _ _ _).mpr ⟨_,(guardIff _ _ _ _).mpr ⟨h,rfl⟩,HeldRoute096.cleanRun _⟩,
    (executes_append step _ _ _ _).mpr ⟨_,(TwoRouteCounts096.legal _ _).1,(TwoRouteCounts096.legal _ _).1⟩⟩

theorem which (s : Room) (a b : Bool) (held : paired s (phase a,phase b)) (x y : Bool) :
    (∃ t, Executes step (offer x y) s t) ↔ x=a ∧ y=b := by
  rw [← selects s a b held x y]
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨_,pre,_⟩ := (executes_append step _ _ _ _).mp h
    obtain ⟨_,g,_⟩ := (executes_append step _ _ _ _).mp pre
    exact ((guardIff _ _ _ _).mp g).1
  · intro h; exact ⟨_,accepted _ _ _ h⟩

private theorem fee (x y : Bool) : charge (offer x y) ⊆ keys := by
  rw [offer,charge_append,charge_append,charge_append,(TwoRouteCounts096.legal x kept).2,
    (TwoRouteCounts096.legal y kept).2,Finset.empty_union,Finset.union_empty]
  apply Finset.union_subset
  · change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators (wire x y))) ∪
      ((∅ : Finset (Fin 2)).map (inrE gTwo) ∪ ∅) ⊆ keys
    rw [Finset.union_empty]
    apply Finset.union_subset (Seeker.Dispatch.wireCost (wire x y))
    intro v h
    obtain ⟨i,hi,_⟩ := Finset.mem_map.mp h
    exact (Finset.notMem_empty i hi).elim
  · unfold clean
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators _)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _

/-- The common prefix precedes both choices. Both are held at one original
cut before the schedule is selected and before even the first grid tick. -/
theorem original : ∃ (base : W) (s : Room), Executes step base source s ∧ charge base = keys ∧
    s.1 = kept.1 ∧ ∀ a b : Bool,
    let z := setRoom a b s
    Executes step (settings a b) s z ∧ paired z (phase a,phase b) ∧ z.1 = kept.1 ∧
    (∀ x y : Bool, (∃ t, Executes step (offer x y) z t) ↔ x=a ∧ y=b) ∧
    Executes step ((base.append (settings a b)).append (offer a b)) source (advance b (advance a kept)) ∧
    charge ((base.append (settings a b)).append (offer a b)) = keys := by
  obtain ⟨n,run,cost,grid,h⟩ := PortSettings093.choose kept 0
  obtain ⟨pre,price,keep,pair⟩ := PortGate093.preparedAt _ _ h 0
  let base := ((TwoRouteCounts096.trial []).append (PortSettings093.tune n)).append (PortGate093.prepare 0)
  let s := PortGate093.ready 0 (PortSettings093.tuned n kept)
  have beginAt : Executes step base source s := (executes_append step _ _ _ _).mpr
    ⟨_,(executes_append step _ _ _ _).mpr ⟨_,(TwoRouteCounts096.supplied []).1,run⟩,pre⟩
  have paid : charge base = keys := by
    dsimp only [base]
    rw [charge_append,charge_append,(TwoRouteCounts096.supplied []).2,
      Finset.union_eq_left.mpr cost,Finset.union_eq_left.mpr price]
  refine ⟨base,s,beginAt,paid,keep.trans grid,?_⟩
  intro a b
  obtain ⟨set,c,hg,held⟩ := bothHeld s pair a b
  have eq := hg.trans (keep.trans grid)
  refine ⟨set,held,eq,which _ _ _ held,?_,?_⟩
  · apply (executes_append step _ _ _ _).mpr
    refine ⟨_,(executes_append step _ _ _ _).mpr ⟨_,beginAt,set⟩,?_⟩
    have endAt := accepted _ _ _ ((selects _ _ _ held _ _).mpr ⟨rfl,rfl⟩)
    rwa [eq] at endAt
  · rw [charge_append,charge_append,paid,Finset.union_eq_left.mpr c,Finset.union_eq_left.mpr (fee a b)]

private theorem routePair (a b : Bool) :
    Executes step (TwoRouteCounts096.trial [b,a]) source (advance b (advance a kept)) := by
  exact (executes_append step _ _ _ _).mpr ⟨_,(executes_append step _ _ _ _).mpr
    ⟨_,(TwoRouteCounts096.supplied []).1,(TwoRouteCounts096.legal a kept).1⟩,
    (TwoRouteCounts096.legal b _).1⟩

private theorem sameCut {g : Ctx} (w : W) (u : Word Fr gTwo g) (s : Room)
    (hw : Executes step w source s) : (∃ t, Executes step (w.append u) source t) ↔
      ∃ t, Executes step u s t := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨v,hv,last⟩ := (executes_append step _ _ _ _).mp h
    exact ⟨t,((Seeker.Pair083.reached83 _ hv).symm.trans (Seeker.Pair083.reached83 _ hw)) ▸ last⟩
  · rintro ⟨t,h⟩
    exact ⟨t,(executes_append step _ _ _ _).mpr ⟨_,hw,h⟩⟩

private theorem paidSwap {g : Ctx} (w v : W) (s : Room) (hw : Executes step w source s)
    (hv : Executes step v source s) (cw : charge w = keys) (cv : charge v = keys)
    (C : NNReal) (u : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,w.append u⟩ ↔ InClass C gTwo source ⟨g,v.append u⟩ := by
  change (_ ∧ ((charge _).card : NNReal) ≤ _) ↔ (_ ∧ ((charge _).card : NNReal) ≤ _)
  rw [sameCut _ _ _ hw,sameCut _ _ _ hv,charge_append,charge_append,cw,cv]

theorem allTests : ∃ base : W, ∀ a b : Bool,
    let word := (base.append (settings a b)).append (offer a b)
    charge word = keys ∧ ∀ (C : NNReal) {g : Ctx} (u : Word Fr gTwo g),
    InClass C gTwo source ⟨g,word.append u⟩ ↔
    InClass C gTwo source ⟨g,(TwoRouteCounts096.trial [b,a]).append u⟩ := by
  obtain ⟨base,_,_,_,_,family⟩ := original
  refine ⟨base,?_⟩
  intro a b
  obtain ⟨_,_,_,_,run,cost⟩ := family a b
  refine ⟨cost,?_⟩
  intro C g u
  exact paidSwap _ _ _ run (routePair a b) cost (TwoRouteCounts096.supplied _).2 C u

theorem pairVersusOmission : ∃ base : W, ∀ (C : NNReal), 3 ≤ cap C gTwo →
    let ask := Word.single TwoRouteCounts096.askHome
    InClass C gTwo source ⟨gTwo,(base.append clean).append ask⟩ ∧
    ¬InClass C gTwo source ⟨gTwo,((base.append (settings false true)).append (offer false true)).append ask⟩ := by
  obtain ⟨base,s0,h,cost,grid,family⟩ := original
  obtain ⟨_,_,_,_,run,pairCost⟩ := family false true
  have idle : Executes step (base.append clean) source kept := by
    apply (executes_append step _ _ _ _).mpr
    refine ⟨_,h,?_⟩; have ends := HeldRoute096.cleanRun s0; rwa [grid] at ends
  have paidIdle : charge (base.append clean) = keys := by
    rw [charge_append,cost,Finset.union_eq_left]
    unfold clean
    change keptFrag _ _ _ (.marks (0,0) (.wire twoModulators _)) ∪ ∅ ⊆ keys
    rw [Finset.union_empty]; exact Seeker.Dispatch.wireCost _
  refine ⟨base,?_⟩
  intro C budget
  have e := TwoRouteCounts096.omitted C budget
  let ask := Word.single TwoRouteCounts096.askHome
  exact ⟨(paidSwap _ _ _ idle (TwoRouteCounts096.supplied []).1 paidIdle
    (TwoRouteCounts096.supplied []).2 C ask).mpr e.2.1,
    fun mixed => e.2.2 ((paidSwap _ _ _ run (routePair false true) pairCost
      (TwoRouteCounts096.supplied _).2 C ask).mp mixed)⟩

end Astra.SideBySideRoutes096
