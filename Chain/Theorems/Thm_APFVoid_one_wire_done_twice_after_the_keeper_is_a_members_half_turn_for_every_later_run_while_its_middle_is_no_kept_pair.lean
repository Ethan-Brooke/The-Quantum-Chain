/-
name: APFVoid_one_wire_done_twice_after_the_keeper_is_a_members_half_turn_for_every_later_run_while_its_middle_is_no_kept_pair
title: One wire done twice after the keeper is a member's half turn for every later run, while its middle is no kept pair
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, when a half turn of the original joint has a step of its own, Closet 77e41074e, void/knock-after-keeper-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 With the headings and the sign of the top left entry kept.
 1. twoActual: the wire once, and twice, are paid runs, and after it twice every later run is as after two early knocks of the first member.
 2. midpointHead: once, the headings read as after one knock.
 3. midpointOutside: once, from the setting with both members alike, no kept delivery of any one pair has every later run alike with it.
 4. howMany: the kept pairs have six readings, and with the middles there are eight.
note: So a step that is paid, and squares to the half turn, need not stay among the pairs' readings. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFVoid_TheWireOfOneKnockDoneOnceMoreOnTheKeptCells
import Theorems.Thm_APFVoid_the_two_members_knocks_may_be_done_after_the_keeper_by_one_fixed_wire_at_the_same_bill_with_every_later_run_alike
import Definitions.Def_APFVoid_TheMembersKnockedAnyNumberOfTimesBeforeTheKeeper

set_option autoImplicit false

namespace Astra.KnockAfterKeeper316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Meet317 (Local wireAt runAt)

open Astra.ExchangeMates316 Astra.SumDetector316 Astra.SumKeeper316

theorem calculated (z : Room) : bitsOf (onceRoom z)=nextBits (bitsOf z) := by
  funext j
  exact interpretation z (gate true 1 0 j)

theorem twoBits : ∀ a b : Signs, ∀ j : Fin 18,
    nextBits (nextBits (bit true a b)) j=bit true (rotate 2 a) b j := by
  decide +kernel

theorem midpointHead : ∀ a b : Signs, ∀ j : Fin 4,
    nextBits (bit true a b) ⟨j.val,by omega⟩=bit true (spin a) b ⟨j.val,by omega⟩ := by decide

theorem beyond : ∀ a b : Signs, ∃ j : Fin 18,
    nextBits (bit true leftSign leftSign) j ≠ bit true a b j := by decide

theorem howMany :
    let old := Finset.univ.image (fun p : Signs × Signs => label (bit true p.1 p.2))
    let mid := Finset.univ.image (fun p : Signs × Signs => label (nextBits (bit true p.1 p.2)))
    old.card=6 ∧ (old ∪ mid).card=8 := by decide

variable {C : NNReal} {hr : Respects C} {x z : Room} {w : Local}

private theorem move {v : Local} {t : Room} (p : Seeker.Persistence307.paid C hr x v t) :
    Seeker.Persistence307.paid C hr x (once v) (onceRoom t) :=
  Seeker.Meet317.applyWire p _ (fun _ => rfl)

theorem twoActual (p : paid C hr x w z) (book : booked z) :
    let v := watched true w
    let t := endRoom true z
    Seeker.Persistence307.paid C hr x (once v) (onceRoom t) ∧
    Seeker.Persistence307.paid C hr x (once (once v)) (onceRoom (onceRoom t)) ∧
    futures C x (once (once v)) (watched true (early w 2 0)) := by
  intro v t
  have mid := move (funded p book true).1
  have fin := move mid
  obtain ⟨q,g,a,b⟩ := executed p 2 0
  have bk : booked (reached z 2 0) := by unfold booked; rw [g]; exact book
  have earlyPaid := (funded q bk true).1
  refine ⟨mid,fin,?_⟩
  have agree : ReturnTest.agrees (onceRoom (onceRoom t)) (endRoom true (reached z 2 0)) := by
    refine ⟨g.symm,?_,?_⟩
    · intro j; fin_cases j <;> rfl
    intro j
    change Fin 18 at j
    have v0 : bitsOf t=bit true (signAt z 0) (signAt z 1) := funext (keptBits p book true)
    have v2 : bitsOf (onceRoom (onceRoom t))=nextBits (nextBits (bit true (signAt z 0) (signAt z 1))) :=
      (calculated _).trans (congrArg nextBits ((calculated _).trans (congrArg nextBits v0)))
    have endVal := keptBits q bk true j
    rw [a,b] at endVal
    exact ((congrFun v2 j).trans (twoBits _ _ j)).trans endVal.symm
  intro k test
  rw [fin.2.2.2.2.2 test,earlyPaid.2.2.2.2.2 test]
  exact and_congr (Seeker.Return297.moves test agree).2 Iff.rfl

private theorem ask {u : Local} {s : Room} (p : Seeker.Persistence307.paid C hr x u s)
    (own : drawn s) (j : Fin 18) :
    (InClass C gTwo x ⟨gTwo,u.append (Astra.RawCrossed316.query j)⟩ ↔ bitsOf s j=true) ∧
    (bitsOf s j=true → ∀ ε, Seeker.Price086.bill86 ε (u.append (Astra.RawCrossed316.query j))=3*ε) := by
  have pass (h : bitsOf s j=true) :=
    Seeker.Meet317.attach p (Astra.RawCrossed316.query j) s.2
      ((Seeker.Cells151.readIff (.inr j) s s).mpr ⟨h,rfl⟩) own (Seeker.Cells151.cost (.inr j))
  refine ⟨⟨?_,fun h => (pass h).2.1⟩,fun h => (pass h).2.2.2.2.1⟩
  intro adm
  obtain ⟨⟨t,e⟩,_⟩ := (p.2.2.2.2.2 _).mp adm
  exact ((Seeker.Cells151.readIff (.inr j) s t).mp e).1

theorem midpointOutside (p : paid C hr x w z) (book : booked z)
    (l : signAt z 0=leftSign) (r : signAt z 1=leftSign)
    {v : Local} {t : Room} (q : paid C hr x v t) (bk : booked t) :
    ¬ futures C x (once (watched true w)) (watched true v) := by
  intro same
  have mid := (twoActual p book).1
  have other := (funded q bk true).1
  obtain ⟨j,diff⟩ := beyond (signAt t 0) (signAt t 1)
  have lx := ask mid (fun _ => rfl) j
  have rx := ask other (by intro i; fin_cases i <;> rfl) j
  have eq := Bool.eq_iff_iff.mpr (lx.1.symm.trans ((same _).trans rx.1))
  have start : bitsOf (endRoom true z)=bit true leftSign leftSign := by
    have h := funext (keptBits p book true)
    rw [l,r] at h
    exact h
  apply diff
  exact ((congrFun ((calculated _).trans (congrArg nextBits start)) j).symm.trans eq).trans (keptBits q bk true j)

end Astra.KnockAfterKeeper316
