/-
name: APFVoid_on_096_three_like_routes_and_one_opposite_arrive_in_the_ratio_minus_three_to_one_with_one_bill_and_one_later_question_tells_them_apart_unless_first_set_alone
title: On 096, three like routes and one opposite arrive in the ratio minus three to one with one bill, and one later question tells them apart unless they are first set alone
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, three against one, Closet void/three-against-one-096, 23 December 2026, message 033; research, carried under record 196. Definitions are placed apart from theorems, a definition's "private" is dropped for that,
 and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. reached, spent, sameBook, signals: two histories from one source, with the same keys and the same book. At one place the one arrives as minus three times the other. A second place carries the same reference in both.
 2. lastRead, referenceArrival, fees, admission: let the field run on. One question of eight units in all is allowed after the one route and refused after the three.
 3. isolatedScale, noPaidSeparator: if that place is first set alone, the two fields are minus three times one another and no paid future tells them apart.
note: Three like and one opposite are told apart by the reference that comes with them, and without it by nothing. It is one family on one service. The general input of oriented multiplicity is not derived. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_TwoHistoriesOn096OneOfThreeLikeRoutesAndOneOfOneOppositeRoute
import Theorems.Thm_APFVoid_one_launch_of_096_gives_every_net_count_by_waiting_two_selections_split_it_on_both_sides_and_one_shared_step_makes_two_histories_one
import Definitions.Def_APFVoid_TheLapsAfterTheServiceOf096TheirFieldsTheTerminalWordAndTheTwoSelections

set_option autoImplicit false

noncomputable section

namespace Astra.ThreeAgainstOne096

open APFPaper6 APFPaper6.TurnRule3 APFPaper1.Continuation APFOne

open APFOne.TicksBeforePair (site)

open APFOne.OccupiedFlight (charge charge_append)

open Seeker.Dispatch (Room keys)

open Seeker.Lineage091 (lapRuns91 move91 flightWord91)

open Astra.EmissionMultiplicity

private theorem flightRow (t : Trial) : upperRow (Flight t).room = lap (upperRow t.room) := rfl

private theorem markRow (s : Room) (q : V3) (b : Bool) :
    upperRow (act (make q b) s) = pulse q (MarkWorld.partOn b (upperRow s q)) := by
  funext p
  change (TwoWaysGrid.madeSecondF q b s.1.2 site p).1 = _
  by_cases e : p=q <;> simp [TwoWaysGrid.madeSecondF,TwoWays.gainSecond,pulse,e,
    upperRow,TwoWaysGrid.zeroJ,nil4]

private theorem markRowT (t : Trial) (q : V3) (b : Bool) :
    upperRow (Mark t q b).room = pulse q (MarkWorld.partOn b (upperRow t.room q)) :=
  markRow _ _ _

private theorem firstRow : upperRow first.room = pulse high ⟨4,0,0,0⟩ := by
  change upperRow (act (make high true) (state 1)) = _
  rw [markRow]
  have h := physicalCount 0 0
  change front (upperRow (state 1) high) = _ at h
  have v : front (upperRow (state 1) high) = 4 := by simpa [imbalance,ways] using h
  have r := congrArg Complex.re v
  have x := congrArg Complex.im v
  simp [front] at r x
  have re : (upperRow (state 1) high).r = 4 := (Int.cast_inj (α := ℝ)).mp r
  simp [MarkWorld.partOn,re,x]

private theorem firstBack : upperRow backHome.room = pulse site ⟨0,0,-4,0⟩ := by
  unfold backHome
  rw [markRowT,flightRow,firstRow]
  rfl

private theorem lowRow : upperRow toLow.room = pulse low ⟨-4,0,0,0⟩ := by
  unfold toLow
  rw [markRowT,flightRow,firstBack]
  rfl

private theorem commonRow : upperRow common.room = lap (pulse site ⟨0,0,0,4⟩) := by
  unfold common
  rw [flightRow,markRowT,flightRow,lowRow]
  rfl

private theorem branchRow (single : Bool) :
    upperRow (branch single).room = pulse (port single) (seed single) := by
  unfold branch
  rw [markRowT,commonRow]
  cases single <;> rfl

private theorem arrivedRow (single : Bool) : upperRow (arrived single).room = arrivals single := by
  unfold arrived
  rw [flightRow,flightRow,flightRow,branchRow]
  rfl

theorem signals (single : Bool) :
    upperRow (arrived single).room signal = (if single then ⟨0,4,0,0⟩ else ⟨0,-12,0,0⟩) ∧
    upperRow (arrived single).room reference = ⟨0,-12,0,0⟩ := by
  rw [arrivedRow]
  cases single <;> decide +kernel

theorem lastRead (single : Bool) :
    MarkWorld.partOn false (upperRow (Flight (arrived single)).room detector) =
      (if single then ⟨0,0,0,-16⟩ else nil4) := by
  rw [flightRow,arrivedRow]
  cases single <;> decide +kernel

private theorem flightRuns {t : Trial} (h : Reached t) : Reached (Flight t) :=
  (executes_append step _ _ _ _).mpr ⟨_,h,(lapRuns91 _ _).1.mpr rfl⟩

private theorem markRuns {t : Trial} (h : Reached t) (q : V3) (b : Bool)
    (v : MarkWorld.partOn b (upperRow t.room q) ≠ nil4) : Reached (Mark t q b) := by
  have allowed : runs (make q b) t.room := by
    refine ⟨site,Or.inl ?_⟩
    cases b <;> change _ ∨ _
    all_goals by_contra! k; exact v (by simp [MarkWorld.partOn,nil4,upperRow,k.1,k.2])
  exact (executes_append step _ _ _ _).mpr ⟨_,h,_,⟨allowed,rfl⟩,rfl⟩

theorem reached (single : Bool) : Reached (arrived single) := by
  have start : Reached first := branchReached false 0
  have b : Reached backHome := markRuns (flightRuns start) _ _ (by rw [flightRow,firstRow]; decide +kernel)
  have l : Reached toLow := markRuns (flightRuns b) _ _ (by rw [flightRow,firstBack]; decide +kernel)
  have both : Reached common := flightRuns (markRuns (flightRuns l) _ _ (by rw [flightRow,lowRow]; decide +kernel))
  have pick : Reached (branch single) := markRuns both _ _ (by rw [commonRow]; cases single <;> decide +kernel)
  exact flightRuns (flightRuns (flightRuns pick))

private theorem flightFee (t : Trial) : charge (Flight t).word = charge t.word := by
  rw [Flight,charge_append,(lapRuns91 t.room t.room).2,Finset.union_empty]

private theorem markFee (t : Trial) (q : V3) (b : Bool) :
    charge (Mark t q b).word = insert (addr q b) (charge t.word) := by
  rw [Mark,charge_append]
  change _ ∪ ({addr q b} ∪ ∅) = _
  simp [Finset.union_comm]

private theorem firstFee : charge first.word = insert (addr high true) keys := by
  change charge (((serviceRun 1).append (.single (probe high))).append (.nil _)) = _
  rw [Word.append_nil,charge_append,(launch _).2]
  change keys ∪ ({addr high true} ∪ ∅) = _
  simp [Finset.union_comm]

theorem spent (single : Bool) : charge (arrived single).word = sharedKeys := by
  unfold arrived branch common toLow backHome
  simp only [flightFee,markFee,firstFee]
  ext x
  cases single <;> simp [port,sharedKeys] <;> tauto

private theorem writesSame (single : Bool) :
    (arrived single).room.1.1 = common.room.1.1 := by
  let key := TiedGrid.wayRec false (0,0) (port single) true
  have hi_ne : TiedGrid.wayRec false (0,0) high true ≠ TiedGrid.wayRec false (0,0) site false := by decide +kernel
  have lo_ne : TiedGrid.wayRec false (0,0) low true ≠ TiedGrid.wayRec false (0,0) site false := by decide +kernel
  have sep : TiedGrid.wayRec false (0,0) high true ≠ TiedGrid.wayRec false (0,0) low true := by decide +kernel
  have yes : common.room.1.1 key = true := by
    change (Function.update (Function.update (Function.update (Function.update (state 1).1.1
      (TiedGrid.wayRec false (0,0) high true) true) (TiedGrid.wayRec false (0,0) site false) true)
        (TiedGrid.wayRec false (0,0) low true) true) (TiedGrid.wayRec false (0,0) site false) true) key = true
    cases single <;> simp [key,port,hi_ne,lo_ne,sep]
  change Function.update common.room.1.1 key true = _
  funext x
  by_cases e : x=key <;> simp [e,yes]

theorem sameBook : (arrived false).room.1.1 = (arrived true).room.1.1 :=
  (writesSame false).trans (writesSame true).symm

-- The same two primitive queries are offered on either reached field.

private theorem readRuns (s : Room) (q : V3) (b : Bool) :
    (∃ z, Executes step (readWord q b) s z) ↔
    MarkWorld.partOn b (upperRow s q) ≠ nil4 := by
  constructor
  · rintro ⟨_,_,⟨_,rfl⟩,_,⟨hit,rfl⟩,_⟩
    obtain ⟨p,seen⟩ := hit
    change TwoWays.secondOpen b (TwoWaysGrid.madeFirstF site true s.1.2 p q) at seen
    by_cases e : p=site
    · subst p
      cases b <;> simp [TwoWaysGrid.madeFirstF,TwoWays.gainFirst,TwoWays.secondOpen,
        MarkWorld.SideOpen,MarkWorld.partOn,upperRow,nil4] at seen ⊢ <;> tauto
    · simp [TwoWaysGrid.madeFirstF,e,TwoWaysGrid.zeroJ,TwoWays.secondOpen,
        MarkWorld.SideOpen] at seen
      cases b <;> simp_all
  · intro nz
    have row : runs selectRow s := by
      refine ⟨q,?_⟩
      change upperRow s q ≠ nil4
      rintro zero
      apply nz
      rw [zero]; cases b <;> rfl
    have col : runs (make q b) (act selectRow s) := by
      refine ⟨site,Or.inl ?_⟩
      change MarkWorld.SideOpen b ((TwoWaysGrid.madeFirstF site true s.1.2 site q).1)
      cases b <;> simp [TwoWaysGrid.madeFirstF,TwoWays.gainFirst,MarkWorld.SideOpen,
        MarkWorld.partOn,upperRow,nil4] at nz ⊢ <;> tauto
    exact ⟨_,_,⟨row,rfl⟩,_,⟨col,rfl⟩,rfl⟩

private theorem atEnd (t : Trial) (ok : Reached t) {g : Ctx} (u : Word Fr gTwo g) :
    (∃ z, Executes step (t.word.append u) source z) ↔ ∃ z, Executes step u t.room z := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨mid,pre,post⟩ := (executes_append step _ _ _ _).mp h
    exact ⟨z,((Seeker.Pair083.reached83 _ pre).symm.trans (Seeker.Pair083.reached83 _ ok)) ▸ post⟩
  · rintro ⟨z,h⟩
    exact ⟨z,(executes_append step _ _ _ _).mpr ⟨_,ok,h⟩⟩

theorem fees (single : Bool) : (charge (compareWord single)).card = 8 := by
  rw [compareWord,charge_append,flightFee,spent]
  change (sharedKeys ∪ ({inlE gTwo (TiedGrid.wayRec true (0,0) site true)} ∪
    ({addr detector false} ∪ ∅))).card = 8
  unfold sharedKeys
  rw [show keys = resource gTwo (pKeepTwo site).val from rfl,ServingMotion.original_records]
  decide +kernel

theorem admission (C : NNReal) (single : Bool) :
    InClass C gTwo source ⟨gTwo,compareWord single⟩ ↔ single = true ∧ 8 ≤ cap C gTwo := by
  change (_ ∧ ((charge _).card : NNReal) ≤ _) ↔ _
  rw [fees]
  change ((∃ z, Executes step ((Flight (arrived single)).word.append (readWord detector false)) source z) ∧ _) ↔ _
  rw [atEnd _ (flightRuns (reached single)),readRuns,lastRead]
  cases single <;> simp [nil4]

-- In a separate control the same reference can actually be selected in either run.

theorem referenceArrival (single : Bool) :
    upperRow (Flight (Mark (arrived single) reference true)).room detector =
      ⟨0,0,0,-12⟩ := by
  rw [flightRow,markRowT,(signals single).2]
  decide +kernel

-- Project the signal before the reference can return. The complete two rooms
-- then differ by exactly the same nonzero scalar at every point of the field.

private theorem isolatedRuns (single : Bool) : Reached (isolated single) := by
  have h := (readRuns (arrived single).room signal true).mpr (by rw [(signals single).1]; cases single <;> decide)
  obtain ⟨_,_,⟨h1,rfl⟩,_,⟨h2,rfl⟩,_⟩ := h
  exact (executes_append step _ _ _ _).mpr ⟨_,reached single,_,⟨h1,rfl⟩,_,⟨h2,rfl⟩,rfl⟩

private theorem scaleRoom {a b : Room} (n : ℤ × ℤ) (book : a.1.1 = b.1.1)
    (field : a.1.2 = CornerScalar.field n b.1.2) (mem : a.2 = b.2) : a = CornerScalar.state n b :=
  Prod.ext (Prod.ext book field) mem

theorem isolatedScale : (isolated false).room = CornerScalar.state (-3,0) (isolated true).room := by
  apply scaleRoom
  · change Function.update (Function.update (arrived false).room.1.1 _ true) _ true =
          Function.update (Function.update (arrived true).room.1.1 _ true) _ true
    rw [sameBook]
  · change (selectedRoom signal (arrived false).room).1.2 =
        CornerScalar.field (-3,0) (selectedRoom signal (arrived true).room).1.2
    rw [selectedField,selectedField,← CornerScalar.localized,(signals false).1,(signals true).1]
    rfl
  · have fly (t : Trial) : (Flight t).room.2 = t.room.2 := rfl
    have mark (t : Trial) (q : V3) (b : Bool) : (Mark t q b).room.2 = t.room.2 := rfl
    have sel (s : Room) : (selectedRoom signal s).2 = s.2 := rfl
    have memory (b : Bool) : (isolated b).room.2 = common.room.2 := by
      simp only [isolated,sel,arrived,fly,branch,mark]
    exact (memory false).trans (memory true).symm

theorem noPaidSeparator (C : NNReal) {g : Ctx} (u : Word Fr gTwo g) :
    InClass C gTwo source ⟨g,(isolated false).word.append u⟩ ↔
    InClass C gTwo source ⟨g,(isolated true).word.append u⟩ := by
  change (_ ∧ ((charge _).card : NNReal) ≤ _) ↔ (_ ∧ ((charge _).card : NNReal) ≤ _)
  rw [atEnd _ (isolatedRuns false),atEnd _ (isolatedRuns true)]
  have fee (b : Bool) : charge (isolated b).word = sharedKeys ∪ charge (terminalWord signal) := by
    change charge ((arrived b).word.append _) = _
    rw [charge_append,spent]
  rw [charge_append,charge_append,fee,fee,isolatedScale]
  exact and_congr_left fun _ => CornerScalar.word (-3,0) (by decide) u _

end Astra.ThreeAgainstOne096
