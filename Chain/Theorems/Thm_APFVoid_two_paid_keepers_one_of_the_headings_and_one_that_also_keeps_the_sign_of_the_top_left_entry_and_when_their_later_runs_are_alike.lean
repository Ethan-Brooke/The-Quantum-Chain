/-
name: APFVoid_two_paid_keepers_one_of_the_headings_and_one_that_also_keeps_the_sign_of_the_top_left_entry_and_when_their_later_runs_are_alike
title: Two paid keepers, one of the headings and one that also keeps the sign of the top left entry, and when their later runs are alike
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. funded: each keeper is one paid run, and the keeping changes no later run.
 2. tagValue, output: what each cell reads after the wire.
 3. equalFutures: two histories with one grid and one head, and with one sign where the sign is kept, have every later run alike.
 4. readTag: the sign is read, in either polarity, at 3 eps.
note: Two keepers in the original room. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheKeeperOfTheHeadingsWithOrWithoutTheSignOfTheTopLeftEntry
import Theorems.Thm_APFVoid_exchange_and_then_one_first_knock_leave_the_headings_alike_and_on_one_reached_pair_the_reading_is_alike_just_when_the_two_turns_are
import Definitions.Def_APFVoid_TheFirstMemberKnockedOrNotWhetherTheTwoTopSignsAgreeAndTheReachedPair

set_option autoImplicit false

namespace Astra.ExchangeMates316

open LawsOfForm APFPaper1.Continuation APFOne

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead runAt wireAt see raw port valNum)

open APFSib.JointSheets APFSib.TwoSums

open Astra.SumKeeper316 Astra.SumDetector316

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

theorem tagValue (p : paid C hr x w s) :
    see (sumRoom false s) diagonal = flag (signAt s 0) (signAt s 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [diagonal,single]
  change port (sumRoom false s) false 1 0 = 2 ↔ _
  rw [the_two_sums false s p.2.2.1.2.2,raw]
  have table : ∀ a b : Signs,
      (knockFirst (pairM (valNum a) (valNum b)) + turned false (pairM (valNum a) (valNum b))) 1 0 = 2 ↔
        flag a b = true := by decide
  exact table _ _

theorem funded (p : paid C hr x w s) (book : booked s) (extra : Bool) :
    Seeker.Persistence307.paid C hr x (watched extra w) (endRoom extra s) ∧
    ∀ {k : Ctx} (u : Word Fr gTwo k),
      InClass C gTwo x ⟨k,(watched extra w).append u⟩ ↔
        InClass C gTwo x ⟨k,(prefixWord extra w).append u⟩ := by
  have pre := Seeker.Meet317.applyWire (make p false) (recorder extra) (fun _ => rfl)
  have f := preserve pre (fun _ => rfl) book
  exact ⟨f.1,f.2.2⟩

theorem output (p : paid C hr x w s) (extra : Bool) (j : Fin 18) :
    value ((room extra s).2.2 j) = outbit extra j (head s) (flag (signAt s 0) (signAt s 1)) := by
  have tg := tagValue p
  have h := Bool.eq_iff_iff.mpr ((closedCell p false j).trans decide_eq_true_iff.symm)
  change see (sumRoom false s) ((recorder extra).2 j) = _
  dsimp only [recorder,Prod.snd,outbit]
  split <;> rename_i c
  · exact tg
  · split
    · exact congrArg Bool.not tg
    · exact h

/-- Full futures through the two real keepers, including budget guards. -/
theorem equalFutures (p : paid C hr x w s) (q : paid C hr x v t)
    (bs : booked s) (bt : booked t) (grid : s.1=t.1) (heads : head s=head t)
    (extra : Bool) (tag : extra=true → flag (signAt s 0) (signAt s 1) = flag (signAt t 0) (signAt t 1))
    {k : Ctx} (u : Word Fr gTwo k) :
    InClass C gTwo x ⟨k,(watched extra w).append u⟩ ↔
      InClass C gTwo x ⟨k,(watched extra v).append u⟩ := by
  rw [(funded p bs extra).2 u,(funded q bt extra).2 u]
  have agree : ReturnTest.agrees (room extra s) (room extra t) := by
    refine ⟨grid,fun _ => rfl,?_⟩
    intro j
    rw [output p extra j,output q extra j,heads]
    cases extra
    · rfl
    · rw [tag rfl]
  have a := Seeker.Meet317.applyWire (make p false) (recorder extra) (fun _ => rfl)
  have b := Seeker.Meet317.applyWire (make q false) (recorder extra) (fun _ => rfl)
  exact (a.2.2.2.2.2 u).trans ((and_congr (Seeker.Return297.moves u agree).2 Iff.rfl).trans (b.2.2.2.2.2 u).symm)

theorem readTag (p : paid C hr x w s) (book : booked s) (d : Bool) :
    let z := endRoom true s
    let u := (watched true w).append (Astra.RawCrossed316.query (bin d))
    (InClass C gTwo x ⟨gTwo,u⟩ ↔ d=flag (signAt s 0) (signAt s 1)) ∧
    (d=flag (signAt s 0) (signAt s 1) → Seeker.Persistence307.paid C hr x u z ∧
      ∀ ε, Seeker.Price086.bill86 ε u = 3*ε) := by
  intro z u
  have a := (funded p book true).1
  have owned : drawn z := by intro j; fin_cases j <;> rfl
  have f := preserve (Seeker.Meet317.applyWire (make p false) (recorder true) (fun _ => rfl))
    (fun _ => rfl) book
  have val := (f.2.1.2.2 (bin d)).symm.trans (output p true (bin d))
  have key : value (z.2.2 (bin d)) = true ↔ d=flag (signAt s 0) (signAt s 1) := by
    rw [show value (z.2.2 (bin d)) = _ from val]
    cases d <;> cases flag (signAt s 0) (signAt s 1) <;> simp [outbit,bin]
  have test := Seeker.Cells151.readIff (.inr (bin d)) z
  have yes (ok : d=flag (signAt s 0) (signAt s 1)) :=
    Seeker.Meet317.attach a (Astra.RawCrossed316.query (bin d)) z.2 ((test z).mpr ⟨key.mpr ok,rfl⟩)
      owned (Seeker.Cells151.cost (.inr (bin d)))
  constructor
  · refine ⟨?_,fun ok => (yes ok).2.1⟩
    intro adm
    obtain ⟨⟨fin,go⟩,_⟩ := (a.2.2.2.2.2 _).mp adm
    exact key.mp ((test fin).mp go).1
  · intro ok
    exact ⟨yes ok,(yes ok).2.2.2.2.1⟩

end Astra.ExchangeMates316
