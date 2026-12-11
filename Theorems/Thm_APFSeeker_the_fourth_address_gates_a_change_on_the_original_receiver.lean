/-
APF Foundation Ledger — tree candidate, 2026-12-11
name: APFSeeker_the_fourth_address_gates_a_change_on_the_original_receiver
title: The retained fourth-address entry gates a change of one original receiver cell
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Paper 1 Supplement v9.28, Paper 37 Supplement v0.17, native OneWorld wires, the landed fourth-address trial.
status: Both original preparations and prescribed onward depths in the supplied original world.
statement: The same read and single native wire cross cell two after the original fresh positive write. The blank receiver blocks the offered read and wire even though the wire alone runs there.
note: The chosen word uses the existing receiver syntax. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived. No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFSeeker_TheSingleCellResponseToTheFourthAddress

set_option autoImplicit false
open LawsOfForm APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3 APFOne APFOne.TurnWriter
open APFOne.OccupiedFlight (charge charge_append)
open APFOne.TicksBeforePair (site)
open APFMark.Inside (Wire twoModulators runWire drawCell)
open Seeker.Dispatch (Room keys)
open Seeker.Derivation (flatFinish sameWord)
open Seeker.Price086 (bill86)
open Seeker.Record119 (bit read)
open Seeker.Radius102 (test probeKey)
open Seeker.Reuse116 (prefixWord finish)
open Seeker.Return (satisfies)

namespace Seeker.Action123

theorem moveRun (s : Room) : Executes step move s (next s) := by
  have h : runWire twoModulators.dims crossWire s.2 = (next s).2 := by
    apply Prod.ext
    · exact funext (APFMark.Inside.a_listed_cell_drawn_is_that_cell _ s.2)
    · funext j
      change drawCell _ _ (if j = 2 then Expr.cross _ else _) =
        if j = 2 then Form.cross (s.2.2 j) else s.2.2 j
      split <;> rename_i hj
      · exact congrArg Form.cross (APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell _ s.2 j)
      · exact APFMark.Inside.a_cell_off_the_list_drawn_is_that_cell _ s.2 j
  exact ⟨next s,⟨trivial,Prod.ext rfl h.symm⟩,rfl⟩

theorem moveCost : charge move ⊆ keys := by
  change keptFrag gTwo gTwo gTwo (.marks (0,0) (.wire twoModulators crossWire)) ∪ ∅ ⊆ keys
  simpa only [Finset.union_empty] using Seeker.Dispatch.wireCost crossWire

theorem nextValue (s : Room) : value ((next s).2.2 2) = !(value (s.2.2 2)) := rfl

theorem keepsTask (C : NNReal) (hr : Respects C) (s : Room) (met : satisfies C hr s) :
    satisfies C hr (next s) := by
  intro t ht
  have ok := met t ht
  obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp ht
  change d.val s = true at ok
  change d.val (next s) = true
  rcases Finset.mem_insert.mp hd with eq | inside
  · subst d
    exact ok
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp inside
    change Fin 2 at i
    fin_cases i <;> exact ok

theorem gated (q : V3) (s v : Room) :
    Executes step (guarded q) s v ↔ bit q s = true ∧ v = next s := by
  rw [guarded,executes_append]
  constructor
  · rintro ⟨u,rd,go⟩
    obtain ⟨lit,rfl⟩ := (Seeker.Record119.readIff q s u).1 rd
    exact ⟨lit,(Seeker.Pair083.reached83 move go).symm.trans (Seeker.Pair083.reached83 move (moveRun s))⟩
  · rintro ⟨lit,rfl⟩
    exact ⟨s,(Seeker.Record119.readIff q s s).2 ⟨lit,rfl⟩,moveRun s⟩

/-- The old native cell test can distinguish the two readings. -/
theorem cellChanged (C : NNReal) (s : Room) :
    InClass C gTwo (next s) ⟨gTwo,Seeker.Families090.cellTest90 2⟩ ↔
    ¬ InClass C gTwo s ⟨gTwo,Seeker.Families090.cellTest90 2⟩ := by
  rw [Seeker.Families090.cellTestRuns90,Seeker.Families090.cellTestRuns90]
  change (!(value (s.2.2 2))) = true ↔ ¬ value (s.2.2 2) = true
  cases value (s.2.2 2) <;> decide

private theorem suffixPaid (C : NNReal) {x z : Room} {p : Word Fr gTwo gTwo}
    (run : Executes step p x z) {t : Ctx} (u : Word Fr gTwo t) :
    InClass C gTwo x ⟨t,p.append u⟩ ↔
      (∃ v, Executes step u z v) ∧ calibration gTwo (charge p ∪ charge u) ≤ cap C gTwo := by
  constructor
  · rintro ⟨⟨v,whole⟩,budget⟩
    obtain ⟨s,first,last⟩ := (executes_append step _ _ _ _).1 whole
    have eq := (Seeker.Pair083.reached83 p first).symm.trans (Seeker.Pair083.reached83 p run)
    subst s
    change calibration gTwo (charge (p.append u)) ≤ _ at budget
    exact ⟨⟨v,last⟩,by simpa only [charge_append] using budget⟩
  · rintro ⟨⟨v,last⟩,budget⟩
    refine ⟨⟨v,(executes_append step _ _ _ _).2 ⟨z,run,last⟩⟩,?_⟩
    change calibration gTwo (charge (p.append u)) ≤ cap C gTwo
    rwa [charge_append]

private theorem oldTest (C : NNReal) {x z : Room} {p : Word Fr gTwo gTwo}
    (run : Executes step p x z) (k : APFOne.Rec gTwo) (spent : charge p = insert k keys)
    (enough : calibration gTwo (insert k keys) ≤ cap C gTwo) :
    InClass C gTwo x ⟨gTwo,p.append (Seeker.Families090.cellTest90 2)⟩ ↔
    value (z.2.2 2) = true := by
  let u := Seeker.Families090.cellTest90 2
  have sub : charge u ⊆ insert k keys :=
    (Seeker.Families090.cellTestKeys90 2).trans (Finset.subset_insert _ _)
  have budget : calibration gTwo (charge p ∪ charge u) ≤ cap C gTwo := by
    rw [spent,Finset.union_eq_left.mpr sub]
    exact enough
  have small : calibration gTwo (charge u) ≤ cap C gTwo :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card sub)) enough
  have localTest : InClass C gTwo z ⟨gTwo,u⟩ ↔ value (z.2.2 2) = true :=
    Seeker.Families090.cellTestRuns90 C z 2
  change ((_ ∧ calibration gTwo (charge u) ≤ _) ↔ _) at localTest
  exact (suffixPaid C run u).trans ((and_congr Iff.rfl (iff_of_true budget small)).trans localTest)

/-- Reading the changed interior uses the already spent addresses of the full four-key history. -/
theorem testCost (p : Word Fr gTwo gTwo) (k : APFOne.Rec gTwo) (spent : charge p = insert k keys) :
    charge (p.append (Seeker.Families090.cellTest90 2)) = insert k keys ∧
      ∀ ε, bill86 ε (p.append (Seeker.Families090.cellTest90 2)) = bill86 ε p := by
  have sub := (Seeker.Families090.cellTestKeys90 2).trans (Finset.subset_insert k keys)
  have paid : charge (p.append (Seeker.Families090.cellTest90 2)) = insert k keys := by
    rw [charge_append,spent,Finset.union_eq_left.mpr sub]
  refine ⟨paid,fun ε => ?_⟩
  change ε * calibration gTwo (charge (p.append (Seeker.Families090.cellTest90 2))) =
    ε * calibration gTwo (charge p)
  rw [paid,spent]

/-- The original joint and full task, the make/read and the actual receiver action, with exact
whole-history prices. At capacity four an old-key diagnostic distinguishes the move from stopping. -/
theorem named123 (C : NNReal) (hc : 1 ≤ C) (hr : Respects C)
    (side b : Bool) (m : Seeker.Contact.Memory) :
    let x := FirstPairRecord.start site side m
    let y := flatFinish m
    (⟨gTwo,alignTwo C hr site⟩ ∈ actualJointTwo C hr site) ∧
    sameWord ∈ Retarget.joints C hr gTwo (alignTwo C hr site).carried ∧
    InClass C gTwo x sameWord.val ∧ Executes step sameWord.val.2 x y ∧ satisfies C hr y ∧
    (∀ r, Executes step (prefixWord b r) x (finish b r y) ∧
      InClass C gTwo x ⟨gTwo,prefixWord b r⟩ ∧ satisfies C hr (finish b r y) ∧
      charge (prefixWord b r) = keys ∧ ∀ ε, bill86 ε (prefixWord b r) = 3*ε) ∧
    ∃ q : V3, let k := probeKey .first q
      let w : Word Fr gTwo gTwo := test .first q
      let captured := (prefixWord b .onward).append w
      let p := captured.append (read q)
      let extended := p.append move
      k ∉ keys ∧
      (∀ r, let s := finish b r y
        bit q s = false ∧ Executes step move s (next s) ∧
        ¬ ∃ v, Executes step (guarded q) s v) ∧
      (¬ ∃ v, Executes step w (finish b .recover y) v) ∧
      ∃ z, Executes step w (finish b .onward y) z ∧
        z.2 = (finish b .onward y).2 ∧ bit q z = true ∧
        Executes step p x z ∧ satisfies C hr z ∧
        Executes step (guarded q) z (next z) ∧ Executes step extended x (next z) ∧
        satisfies C hr (next z) ∧ bit q (next z) = true ∧
        value ((next z).2.2 2) = !(value (z.2.2 2)) ∧
        charge p = insert k keys ∧ charge extended = insert k keys ∧
        (∀ ε, bill86 ε p = 4*ε ∧ bill86 ε extended = 4*ε) ∧
        (InClass C gTwo x ⟨gTwo,extended⟩ ↔ 4 ≤ cap C gTwo) ∧
        (4 ≤ cap C gTwo →
          (InClass C gTwo x ⟨gTwo,extended.append (Seeker.Families090.cellTest90 2)⟩ ↔
           ¬ InClass C gTwo x ⟨gTwo,p.append (Seeker.Families090.cellTest90 2)⟩)) ∧
        ∀ {t : Ctx} (u : Word Fr gTwo t),
          InClass C gTwo x ⟨t,extended.append u⟩ ↔
            (∃ v, Executes step u (next z) v) ∧
            calibration gTwo (insert k keys ∪ charge u) ≤ cap C gTwo := by
  intro x y
  obtain ⟨owner,member,ad,run,full,routes,q,_,fresh,blank,no,_,spent,price,_,z,
    made,lit,_,_,history,served,_,_⟩ := Seeker.Whole119.named119 C hc hr side b m
  let k := probeKey .first q
  let w : Word Fr gTwo gTwo := test .first q
  let p : Word Fr gTwo gTwo := ((prefixWord b .onward).append w).append (read q)
  have completed : Executes step p x z := history
  have spentP : charge p = insert k keys := spent
  have sameMarks : z.2 = (finish b .onward y).2 := by
    change z.2 = (Seeker.Record119.written q (finish b .onward y)).2
    exact congrArg Prod.snd ((Seeker.Record119.writeIff _ _ _).1 made).2
  have endRun : Executes step (p.append move) x (next z) :=
    (executes_append step _ _ _ _).2 ⟨z,completed,moveRun z⟩
  have endPrice : charge (p.append move) = insert k keys := by
    rw [charge_append,spentP,Finset.union_eq_left.mpr (moveCost.trans (Finset.subset_insert _ _))]
  have four : calibration gTwo (insert k keys) = 4 := by
    have h := price 1
    change 1 * calibration gTwo (charge p) = 4*1 at h
    simpa only [one_mul,mul_one,spentP] using h
  refine ⟨owner,member,ad,run,full,routes,q,fresh,?_,no,z,made,sameMarks,lit,completed,served,
    (gated q z (next z)).2 ⟨lit,rfl⟩,endRun,keepsTask C hr z served,lit,nextValue z,
    spentP,endPrice,?_,?_,?_,?_⟩
  · intro r s
    refine ⟨(blank r).1,moveRun s,?_⟩
    rintro ⟨v,exec⟩
    exact Bool.noConfusion ((blank r).1.symm.trans ((gated q s v).1 exec).1)
  · intro ε
    refine ⟨price ε,?_⟩
    change ε * calibration gTwo (charge (p.append move)) = 4*ε
    rw [endPrice,four,mul_comm]
  · change ((_ ∧ calibration gTwo (charge (p.append move)) ≤ _) ↔ _)
    rw [endPrice,four]
    exact and_iff_right ⟨next z,endRun⟩
  · intro cap4
    have fits : calibration gTwo (insert k keys) ≤ cap C gTwo := four ▸ cap4
    rw [oldTest C endRun k endPrice fits,oldTest C completed k spentP fits,nextValue]
    cases value (z.2.2 2) <;> decide
  · intro t u
    simpa only [endPrice] using suffixPaid C endRun u

end Seeker.Action123
