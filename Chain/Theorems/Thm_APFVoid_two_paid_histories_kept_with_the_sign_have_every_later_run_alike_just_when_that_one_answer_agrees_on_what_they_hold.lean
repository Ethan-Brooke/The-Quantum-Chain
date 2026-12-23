/-
name: APFVoid_two_paid_histories_kept_with_the_sign_have_every_later_run_alike_just_when_that_one_answer_agrees_on_what_they_hold
title: Two paid histories kept with the sign have every later run alike just when that one answer agrees on what they hold
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, exchange the two members and then knock the first, Closet 8c27fc359, void/exchange-mates-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems, and a definition's "private" is dropped for that. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 For two paid histories with one grid and the book kept.
 1. headingRead: each heading question is answered at 3 eps.
 2. exactOneNumber: the title.
note: So all that this keeper tells of a single pair is one additive answer of two whole numbers. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K4 are discharged only in the scopes of records 253, 255, 256 and 257.
No claim that K5, or any of its clauses, is discharged.
-/
import Theorems.Thm_APFVoid_from_both_original_launches_and_all_sixteen_settings_exchange_is_unseen_until_a_first_knock_and_then_the_kept_sign_sees_it_in_eight
import Theorems.Thm_APFVoid_one_additive_whole_number_answer_respects_exchange_and_tells_single_pairs_as_the_keeper_does_and_yet_loses_a_product_on_four_terms
import Definitions.Def_APFVoid_WhenTwoHistoriesHaveEveryLaterRunAlike
import Definitions.Def_APFVoid_TheAnswerThatIsTheProductWithTheTopLeftEntryAdded

set_option autoImplicit false

namespace Astra.ExchangeMates316

open APFOne LawsOfForm APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233

open Seeker.Meet317 (Local raw)

open APFSib.JointSheets

open Astra.SumDetector316 Astra.SumKeeper316

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

theorem headingRead (p : paid C hr x w s) (book : booked s) (extra i n : Bool) :
    let z := endRoom extra s
    let u := (watched extra w).append (probe i n)
    (InClass C gTwo x ⟨gTwo,u⟩ ↔ component (head s) i = threshold n) ∧
      (component (head s) i = threshold n →
        Seeker.Persistence307.paid C hr x u z ∧ ∀ ε, Seeker.Price086.bill86 ε u = 3*ε) := by
  intro z u
  have a := (funded p book extra).1
  have f := preserve (Seeker.Meet317.applyWire (make p false) (recorder extra) (fun _ => rfl))
    (fun _ => rfl) book
  have e := (f.2.1.2.2 (addr i n)).symm.trans (output p extra (addr i n))
  have h : value (z.2.2 (addr i n)) = true ↔ component (head s) i = threshold n := by
    rw [show value (z.2.2 (addr i n)) = _ from e]
    cases extra <;> cases i <;> cases n <;> exact decide_eq_true_iff
  have own : drawn z := by intro j; fin_cases j <;> rfl
  have test := Seeker.Cells151.readIff (.inr (addr i n)) z
  have yes (ok : component (head s) i = threshold n) :=
    Seeker.Meet317.attach a (probe i n) z.2 ((test z).mpr ⟨h.mpr ok,rfl⟩) own (Seeker.Cells151.cost (.inr (addr i n)))
  constructor
  · refine ⟨?_,fun ok => (yes ok).2.1⟩
    intro adm
    obtain ⟨⟨fin,go⟩,_⟩ := (a.2.2.2.2.2 _).mp adm
    exact h.mp ((test fin).mp go).1
  · intro ok
    exact ⟨yes ok,(yes ok).2.2.2.2.1⟩

theorem exactOneNumber (p : paid C hr x w s) (q : paid C hr x v t)
    (bs : booked s) (bt : booked t) (grid : s.1=t.1) :
    futures C x (watched true w) (watched true v) ↔ oneNumber (joint s.2) = oneNumber (joint t.2) := by
  have bridge : oneNumber (joint s.2) = oneNumber (joint t.2) ↔ head s = head t ∧
      flag (signAt s 0) (signAt s 1) = flag (signAt t 0) (signAt t 1) := by
    rw [raw,raw,headings,headings]
    exact sameOnSingles _ _ _ _
  rw [bridge]
  constructor
  · intro tests
    let bit := flag (signAt s 0) (signAt s 1)
    have yes := (readTag p bs bit).1.mpr rfl
    have tag := (readTag q bt bit).1.mp ((tests (Astra.RawCrossed316.query (bin bit))).mp yes)
    obtain ⟨i,n,l⟩ := coverage.1 (signAt s 0) (signAt s 1)
    obtain ⟨j,k,r⟩ := coverage.1 (signAt t 0) (signAt t 1)
    have ls := (headings s).trans l
    have rs := (headings t).trans r
    have det : ∀ i n j k, component (axis j k) i = threshold n ↔ axis i n = axis j k := by decide
    have get : component (head s) i = threshold n ↔ component (head t) i = threshold n :=
      ((headingRead p bs true i n).1.symm.trans (tests (probe i n))).trans (headingRead q bt true i n).1
    rw [ls,rs] at get ⊢
    exact ⟨(det i n j k).mp (get.mp ((det i n i n).mpr rfl)),tag⟩
  · rintro ⟨heads,tag⟩ k test
    exact equalFutures p q bs bt grid heads true (fun _ => tag) test

end Astra.ExchangeMates316
