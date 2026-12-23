/-
name: APFVoid_the_two_members_knocks_may_be_done_after_the_keeper_by_one_fixed_wire_at_the_same_bill_with_every_later_run_alike
title: The two members' knocks may be done after the keeper by one fixed wire, at the same bill, with every later run alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, when a half turn of the original joint has a step of its own, Closet 77e41074e, void/knock-after-keeper-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 From any paid run of the original service with its book kept.
 1. executed, keptBits: the knocks done early are paid runs, and what the keeper's cells then read.
 2. postpone: for counts as in the last theorem of the packet, keeping first and doing the wire is one paid run, and every later run is allowed after it just when
    it is allowed after the knocks and then the keeping.
note: A paid history in the original room. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Definitions.Def_APFVoid_TheMembersKnockedAnyNumberOfTimesBeforeTheKeeper
import Theorems.Thm_APFVoid_one_fixed_wire_on_the_kept_cells_does_any_knocks_of_the_two_members_on_the_headings_and_beside_the_kept_sign_only_counts_of_one_parity
import Definitions.Def_APFVoid_KnocksOfTheTwoMembersCountedByFourAndTheWiresThatDoThemOnTheKeptCells

set_option autoImplicit false

namespace Astra.KnockAfterKeeper316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Meet317 (Local Lead see wireAt runAt)

open Astra.ExchangeMates316 Astra.SumDetector316 Astra.SumKeeper316

variable {C : NNReal} {hr : Respects C} {x z : Room} {w : Local}

private theorem run (p : paid C hr x w z) (i : Fin 2) (n : ℕ) :
    paid C hr x (knocks i w n) (states i z n) ∧ (states i z n).1=z.1 ∧
    signAt (states i z n) i = (spin^[n]) (signAt z i) ∧
    ∀ j, i ≠ j → signAt (states i z n) j = signAt z j := by
  induction n with
  | zero => exact ⟨p,rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨q,g,a,b⟩ := ih
    refine ⟨turnPaid q i,g,?_,fun j h => (signOther _ i j h.symm).trans (b j h)⟩
    rw [states,signTurn _ q.2.2.1.2.2 i,a,Function.iterate_succ_apply']

theorem executed (p : paid C hr x w z) (r s : Count) :
    paid C hr x (early w r s) (reached z r s) ∧ (reached z r s).1=z.1 ∧
    signAt (reached z r s) 0 = rotate r (signAt z 0) ∧
    signAt (reached z r s) 1 = rotate s (signAt z 1) := by
  obtain ⟨q,g,a,b⟩ := run p 0 r.val
  obtain ⟨t,h,c,d⟩ := run q 1 s.val
  exact ⟨t,h.trans g,(d 0 (by decide)).trans a,c.trans (congrArg _ (b 1 (by decide)))⟩

theorem keptBits (p : paid C hr x w z) (book : booked z) (e : Bool) (j : Fin 18) :
    value ((endRoom e z).2.2 j) = bit e (signAt z 0) (signAt z 1) j := by
  have h := preserve (Seeker.Meet317.applyWire (make p false) (recorder e) (fun _ => rfl))
    (fun _ => rfl) book
  exact (h.2.1.2.2 j).symm.trans ((output p e j).trans (by rw [headings]; rfl))

/-- One fixed native wire reads the already kept records. -/
theorem postpone (p : paid C hr x w z) (book : booked z) (e : Bool) (r s : Count)
    (ok : compatible e r s = true) :
    let v := (watched e w).append (wireAt (wire e r s))
    let u := watched e (early w r s)
    Seeker.Persistence307.paid C hr x v (runAt (wire e r s) (endRoom e z)) ∧
    Seeker.Persistence307.paid C hr x u (endRoom e (reached z r s)) ∧
    futures C x v u := by
  intro v u
  obtain ⟨q,g,a,b⟩ := executed p r s
  have book' : booked (reached z r s) := by unfold booked; rw [g]; exact book
  have l := Seeker.Meet317.applyWire (funded p book e).1 (wire e r s) (fun _ => rfl)
  have h := (funded q book' e).1
  refine ⟨l,h,?_⟩
  have agree : ReturnTest.agrees (runAt (wire e r s) (endRoom e z)) (endRoom e (reached z r s)) := by
    refine ⟨?_,?_,?_⟩
    · exact g.symm
    · intro j; fin_cases j <;> rfl
    intro j
    change see (endRoom e z) (gate e r s j).expr = _
    rw [interpretation]
    have values : (fun j => value ((endRoom e z).2.2 j)) = bit e (signAt z 0) (signAt z 1) :=
      funext (keptBits p book e)
    change Fin 18 at j
    refine (congrArg (fun f => (gate e r s j).eval f) values).trans ((truth e r s ok _ _ j).trans ?_)
    exact (keptBits q book' e j |>.trans (by rw [a,b])).symm
  intro k test
  rw [l.2.2.2.2.2 test,h.2.2.2.2.2 test]
  exact and_congr (Seeker.Return297.moves test agree).2 Iff.rfl

end Astra.KnockAfterKeeper316
