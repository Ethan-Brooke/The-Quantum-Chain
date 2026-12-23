/-
name: APFVoid_from_both_original_launches_knocks_can_be_done_after_the_keeper_on_a_pair_and_its_exchange_just_when_the_same_wire_does_them_everywhere
title: From both original launches knocks can be done after the keeper on a pair and its exchange just when the same wire does them everywhere
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, when a half turn of the original joint has a step of its own, Closet 77e41074e, void/knock-after-keeper-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. separated: with the kept sign and counts of unlike parity, one fixed question is answered yes on the pair and its opposite on the exchanged pair, each at 3 eps.
 2. criterion: some one word done after the keeper gives what the early knocks give, on the pair and on its exchange, just when the counts are as in the wire's rule.
 3. original: both launches reach that pair. counts: sixteen of sixteen on the headings, eight of sixteen with the sign.
 4. sameWire: on the headings either member's one knock is done by one and the same wire; with the sign kept, either member's two knocks are.
note: A trial in the original room. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
-/
import Theorems.Thm_APFVoid_the_two_members_knocks_may_be_done_after_the_keeper_by_one_fixed_wire_at_the_same_bill_with_every_later_run_alike
import Definitions.Def_APFVoid_TheMembersKnockedAnyNumberOfTimesBeforeTheKeeper

set_option autoImplicit false

namespace Astra.KnockAfterKeeper316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132 Seeker.Sheet222

open Seeker.Frame194 (exchangeWord exchangeRoom swapCtx)

open Seeker.Meet317 (Local wireAt)

open Astra.ExchangeMates316 Astra.SumDetector316 Astra.SumKeeper316

variable {C : NNReal} {hr : Respects C} {x z : Room} {w : Local}

/-- The same test or word after two indistinguishable delivered histories. -/
private theorem suffix {u v : Local} (eq : futures C x u v) (k : Local) :
    futures C x (u.append k) (v.append k) := by
  intro t f
  simp only [Word.append_assoc]
  exact eq _

private theorem exchangeRoomFacts (book : booked z) :
    booked (exchangeRoom z) ∧ signAt (exchangeRoom z) 0=signAt z 1 ∧
    signAt (exchangeRoom z) 1=signAt z 0 := by
  refine ⟨book,?_,?_⟩ <;> unfold signAt
  · rw [(swapCtx z).1]
  · rw [(swapCtx z).2]

theorem separated (p : paid C hr x w z) (book : booked z)
    (left : signAt z 0=leftSign) (right : signAt z 1=rightSign)
    (r s : Count) (no : compatible true r s=false) :
    let a := early w r s
    let b := early (w.append exchangeWord) r s
    ¬ futures C x (watched true a) (watched true b) ∧
    ∃ d : Bool,
      (∀ t : Bool, (InClass C gTwo x ⟨gTwo,(watched true a).append (Astra.RawCrossed316.query (bin t))⟩ ↔ t=d) ∧
        (InClass C gTwo x ⟨gTwo,(watched true b).append (Astra.RawCrossed316.query (bin t))⟩ ↔ t=(!d))) ∧
      (∀ ε, Seeker.Price086.bill86 ε ((watched true a).append (Astra.RawCrossed316.query (bin d)))=3*ε) ∧
      (∀ ε, Seeker.Price086.bill86 ε ((watched true b).append (Astra.RawCrossed316.query (bin (!d))))=3*ε) := by
  intro a b
  obtain ⟨pz,g,u,v⟩ := executed p r s
  obtain ⟨bs,sl,sr⟩ := exchangeRoomFacts book
  obtain ⟨pt,h,i,j⟩ := executed (Seeker.Refine314.exchange p) r s
  let src := reached z r s
  let dst := reached (exchangeRoom z) r s
  have zs : booked src := by change booked (reached z r s); unfold booked; rw [g]; exact book
  have ts : booked dst := by change booked (reached (exchangeRoom z) r s); unfold booked; rw [h]; exact bs
  let d := flag (signAt src 0) (signAt src 1)
  have ne : d ≠ flag (signAt dst 0) (signAt dst 1) := by
    dsimp only [d,src,dst]
    rw [u,v,i,j,sl,sr,left,right]
    exact lost r s no
  have flip : flag (signAt dst 0) (signAt dst 1) = !d :=
    (show ∀ m n : Bool, m ≠ n → n = !m from by decide) _ _ ne
  have l (t : Bool) := readTag pz zs t
  have k (t : Bool) := readTag pt ts t
  have yes := (l d).1.mpr rfl
  refine ⟨fun eq => ne ((k d).1.mp ((eq _).mp yes)), d,?_,((l d).2 rfl).2,((k (!d)).2 flip.symm).2⟩
  intro t
  exact ⟨(l t).1,(k t).1.trans (by rw [← flip])⟩

/-- A common suffix on the two named exchange mates exists exactly when the
    very same fixed wire works on every paid preparation. -/
theorem criterion (p : paid C hr x w z) (book : booked z)
    (left : signAt z 0=leftSign) (right : signAt z 1=rightSign) (e : Bool) (r s : Count) :
    (∃ k : Local, ∀ swap : Bool,
      let v := if swap then w.append exchangeWord else w
      futures C x ((watched e v).append k) (watched e (early v r s))) ↔ compatible e r s=true := by
  constructor
  · rintro ⟨k,test⟩
    by_contra! no
    cases e with
    | false => simp [compatible] at no
    | true =>
      have bad : compatible true r s = false := Bool.eq_false_iff.mpr no
      have neither := (separated p book left right r s bad).1
      have old : futures C x (watched true w) (watched true (w.append exchangeWord)) :=
        (comparison p book false true).2 (by simp)
      apply neither
      intro t f
      exact ((test false f).symm.trans (suffix old k f)).trans (test true f)
  · intro ok
    refine ⟨wireAt (wire e r s),?_⟩
    intro sw
    cases sw with
    | false => exact (postpone p book e r s ok).2.2
    | true => exact (postpone (Seeker.Refine314.exchange p) (exchangeRoomFacts book).1 e r s ok).2.2

theorem original (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) (side : Bool) :
    let x := Seeker.Source241.initial (Astra.Launch316.realInput side)
    ∃ (w : Local) (z : Room), paid C hr x w z ∧ booked z ∧ signAt z 0=leftSign ∧ signAt z 1=rightSign ∧
      ∀ e r s, (∃ k : Local, ∀ sw : Bool,
        let v := if sw then w.append exchangeWord else w
        futures C x ((watched e v).append k) (watched e (early v r s))) ↔ compatible e r s=true := by
  intro x
  obtain ⟨w,z,p,b,l,r,_⟩ := Astra.ExchangeMates316.original C hc hr side leftSign rightSign
  exact ⟨w,z,p,b,l,r,criterion p b l r⟩

/-- Each index denotes its actual number of quarter turns modulo four. -/
theorem counts :
    (Finset.univ.filter (fun p : Count × Count => compatible false p.1 p.2)).card = 16 ∧
    (Finset.univ.filter (fun p : Count × Count => compatible true p.1 p.2)).card = 8 := by decide

/-- The same late wire implements either member's quarter turn on the heading
    recorder. Even with the diagonal retained, either member's half turn has
    the very same late implementation. -/
theorem sameWire : wire false 1 0 = wire false 0 1 ∧
    wire true 2 0 = wire true 0 2 := by
  exact ⟨rfl,rfl⟩

end Astra.KnockAfterKeeper316
