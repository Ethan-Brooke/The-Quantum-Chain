/-
name: APFVoid_a_second_fixed_wire_gives_the_same_four_answers_at_the_same_bill_and_keeps_which_sum_was_made_so_it_leaves_exactly_eight_cases
title: A second fixed wire gives the same four answers at the same bill and keeps which sum was made, so it leaves exactly eight cases
inputs_revision: 2026-11-28.1
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, what the original keeper requires of the two reference sums, Closet 3c1fa86c9, void/reference-duty-316, 22 December 2026;
 research, carried under record 196. Definitions are placed apart from theorems. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. funded, sameHeading: the second wire is run and paid, and answers the four heading questions as the first does.
 2. tag, separate: it keeps one bit more, and one fixed question reads which sum was made.
 3. exactEight: two paid states have every later run alike exactly when their headings are the same and the same sum was made.
note: Void: asking for the four answers, the task and the bill leaves both wires open. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
No claim that K1 to K5, or any of their clauses, is discharged.
-/
import Definitions.Def_APFVoid_TheWireThatReadsTheHeadingAndKeepsWhichSumWasMade
import Theorems.Thm_APFVoid_the_heading_wire_leaves_exactly_four_cases_and_from_the_original_launch_the_keeper_still_leaves_the_two_sums_apart

set_option autoImplicit false

namespace Astra.SumRival316

open APFOne APFPaper1.Continuation LawsOfForm

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Sheet222 Seeker.Keep233

open Seeker.Meet317 (Local Lead see runAt wireAt)

open APFSib.TwoSums

open Astra.SumKeeper316 Astra.SumDetector316

variable {C : NNReal} {hr : Respects C} {x s t : Room} {w v : Local}

theorem funded (p : paid C hr x w s) (o : Bool) :
    Seeker.Persistence307.paid C hr x (history w o) (stored o s) :=
  Seeker.Meet317.applyWire (make p o) bothWire (fun _ => rfl)

private theorem queryLaw {z : Room} {u : Local} (p : Seeker.Persistence307.paid C hr x u z)
    (own : drawn z) (j : Fin 18) :
    (InClass C gTwo x ⟨gTwo,u.append (Astra.RawCrossed316.query j)⟩ ↔ value (z.2.2 j) = true) ∧
    (value (z.2.2 j) = true → Seeker.Persistence307.paid C hr x (u.append (Astra.RawCrossed316.query j)) z) := by
  have back (h : value (z.2.2 j) = true) := Seeker.Meet317.attach p (Astra.RawCrossed316.query j) z.2
    ((Seeker.Cells151.readIff (.inr j) z z).mpr ⟨h,rfl⟩) own (Seeker.Cells151.cost (.inr j))
  refine ⟨⟨?_,fun h => (back h).2.1⟩,back⟩
  intro go
  obtain ⟨⟨y,e⟩,_⟩ := (p.2.2.2.2.2 _).mp go
  exact ((Seeker.Cells151.readIff (.inr j) _ _).mp e).1

theorem sameHeading (p : paid C hr x w s) (o i n : Bool) :
    (InClass C gTwo x ⟨gTwo,(history w o).append (probe i n)⟩ ↔ component (head s) i = threshold n) ∧
    (component (head s) i = threshold n → Seeker.Persistence307.paid C hr x
      ((history w o).append (probe i n)) (stored o s)) := by
  have q := queryLaw (funded p o) (fun _ => rfl) (addr i n)
  have val : value ((stored o s).2.2 (addr i n)) = true ↔ component (head s) i = threshold n := by
    have eq : (stored o s).2.2 (addr i n) = (closed o s).2.2 (addr i n) := by
      cases i <;> cases n <;> rfl
    rw [eq]
    cases i <;> cases n <;> exact closedCell p o _
  exact ⟨q.1.trans val,fun ok => q.2 (val.mpr ok)⟩

theorem tag (p : paid C hr x w s) (o d : Bool) :
    value ((stored o s).2.2 (bin d)) = true ↔ d=o := by
  have h := the_test_of_the_sum o s p.2.2.1.2.2
  cases d
  · change Seeker.Meet317.lit (asked o s) false = true ↔ _
    rw [h.1]
    cases o <;> decide
  · change Seeker.Meet317.lit (asked o s) true = true ↔ _
    rw [h.2]
    exact eq_comm

theorem separate (p : paid C hr x w s) (o d : Bool) :
    (InClass C gTwo x ⟨gTwo,(history w o).append (Astra.RawCrossed316.query (bin d))⟩ ↔ d=o) ∧
    (d=o → Seeker.Persistence307.paid C hr x
      ((history w o).append (Astra.RawCrossed316.query (bin d))) (stored o s)) := by
  have q := queryLaw (funded p o) (fun _ => rfl) (bin d)
  exact ⟨q.1.trans (tag p o d),fun eq => q.2 ((tag p o d).mpr eq)⟩

theorem exactEight (p : paid C hr x w s) (q : paid C hr x v t) (g : s.1 = t.1) (o b : Bool) :
    (∀ {k : Ctx} (u : Word Fr gTwo k), InClass C gTwo x ⟨k,(history w o).append u⟩ ↔
      InClass C gTwo x ⟨k,(history v b).append u⟩) ↔ head s = head t ∧ o=b := by
  constructor
  · intro tests
    have forward := tests (Astra.RawCrossed316.query (bin o))
    have eq := (separate q b o).1.mp (forward.mp ((separate p o o).1.mpr rfl))
    refine ⟨?_,eq⟩
    obtain ⟨i,n,h⟩ := coverage.1 (signAt s 0) (signAt s 1)
    obtain ⟨j,k,l⟩ := coverage.1 (signAt t 0) (signAt t 1)
    have hs := (headings s).trans h
    have ht := (headings t).trans l
    have f := ((sameHeading p o i n).1.symm.trans (tests (probe i n))).trans (sameHeading q b i n).1
    rw [hs,ht] at f ⊢
    have ax : ∀ i n j k, component (axis j k) i = threshold n ↔ axis i n = axis j k := by decide
    exact (ax i n j k).mp (f.mp ((ax i n i n).mpr rfl))
  · rintro ⟨heads,rfl⟩ k u
    have agree : ReturnTest.agrees (stored o s) (stored o t) := by
      refine ⟨g,fun _ => rfl,?_⟩
      intro j
      apply Bool.eq_iff_iff.mpr
      by_cases a : j = 16
      · subst j; exact (tag p o false).trans (tag q o false).symm
      by_cases b : j = 17
      · subst j; exact (tag p o true).trans (tag q o true).symm
      have other (h : Room) : (stored o h).2.2 j = (closed o h).2.2 j := by
        have a' : j.val ≠ 16 := fun e => a (Fin.ext e)
        have b' : j.val ≠ 17 := fun e => b (Fin.ext e)
        change APFMark.Inside.drawCell _ _ (if j.val=16 then _ else if j.val=17 then _ else _) = _
        rw [if_neg a',if_neg b']
        rfl
      rw [other,other,closedCell p o j,closedCell q o j,heads]
    rw [(funded p o).2.2.2.2.2 u,(funded q o).2.2.2.2.2 u]
    exact and_congr (Seeker.Return297.moves u agree).2 Iff.rfl

end Astra.SumRival316
