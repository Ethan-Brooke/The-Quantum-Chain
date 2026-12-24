/-
name: APFVoid_after_any_finite_run_of_knocks_of_either_member_one_wire_fixed_by_its_length_brings_back_the_starting_heading_at_three_epsilon
title: After any finite run of knocks of either member, one wire fixed by its length brings back the starting heading, at three epsilon
inputs_revision: 2026-12-21.3
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: Void, 316, the independent joint at three stops, Closet f99bf4dca, void/three-stop-reading-316, 22 December 2026; research, carried under record 196. Definitions are placed apart from
 theorems, a definition's "private" is dropped for that, and raised limits are taken out. No statement is changed.
status: PROVED (standard axioms or fewer).
statement: in words.
 1. walk, returns: after any finite run of knocks of the two in any order, one wire fixed by the length of the run gives all the paid futures of the first delivery with headings alone.
 2. carriedTest: any yes or no of the starting heading can be asked after it, and a yes is three epsilon for the whole trial.
 3. needsBoth: every question that is not constant and can be told at both times changes with either member alone, whatever the other is.
note: The length of the run is known. The room is the original two-way room, which by rows 4020 and 4021 does not meet P2 as installed or record 250. P10 is not derived and stays counted, once. No lane. No claim that the transfer is forced, that the carrier gap is closed or narrowed, or that Born is derived.
This row discharges no obligation. K1 to K5 are discharged only in the scopes of records 253, 255, 256, 257 and 258.
The closing theorem is an end only in the scope of record 259.
-/
import Definitions.Def_APFVoid_ARunOfKnocksOfEitherMemberAndTheWireThatBringsBackTheHeadingFromItsLength
import Theorems.Thm_APFVoid_what_fixed_words_can_tell_at_both_delivery_times_is_exactly_the_yes_or_no_questions_of_the_four_products_on_both_original_launches

set_option autoImplicit false

namespace Astra.CommonRead316

open LawsOfForm APFOne APFPaper1.Continuation

open Seeker.Dispatch (Room)

open Seeker.Self232 Seeker.Keep233 Seeker.Knock132

open Seeker.Meet317 (Local Lead wireAt runAt see)

open Astra.SumKeeper316 Astra.ExchangeMates316 Astra.KnockAfterKeeper316

variable {C : NNReal} {hr : Respects C} {x s : Room} {w : Local}

theorem walk (p : paid C hr x w s) (turns : List Bool) :
    paid C hr x (travel w turns) (arrive s turns) ∧ (arrive s turns).1 = s.1 ∧
    (prev^[turns.length]) (lamp (signs (arrive s turns))) = lamp (signs s) := by
  induction turns generalizing w s with
  | nil => exact ⟨p,rfl,rfl⟩
  | cons i rest ih =>
    obtain ⟨q,g,a⟩ := atCut p (some i)
    obtain ⟨r,h,back⟩ := ih q
    refine ⟨r,h.trans g,?_⟩
    rw [List.length_cons, Function.iterate_succ_apply']
    exact (congrArg prev back).trans ((congrArg (fun z => prev (lamp z)) a).trans (oldLamp i _))

private theorem oneHot : ∀ (s : Setting) (j : Fin 18),
    bit false s.1 s.2 j = decide (lamp s = slot j) := by decide

theorem returns (p : paid C hr x w s) (b : booked s) (turns : List Bool) :
    let u := (watched true (travel w turns)).append (wireAt (restore turns.length))
    let z := runAt (restore turns.length) (endRoom true (arrive s turns))
    Seeker.Persistence307.paid C hr x u z ∧
    (∀ ε, Seeker.Price086.bill86 ε u = 3*ε) ∧ futures C x u (watched false w) := by
  intro u z
  obtain ⟨q,g,back⟩ := walk p turns
  have bz : booked (arrive s turns) := by unfold booked; rw [g]; exact b
  have l := Seeker.Meet317.applyWire (funded q bz true).1 (restore turns.length) (fun _ => rfl)
  have r := (funded p b false).1
  refine ⟨l,l.2.2.2.2.1,?_⟩
  have agree : ReturnTest.agrees z (endRoom false s) := by
    refine ⟨g,?_,?_⟩
    · intro j; fin_cases j <;> rfl
    intro j
    let f (h : Fin 4) := decide ((prev^[turns.length]) h = slot j)
    change see (endRoom true (arrive s turns)) (askGate f).expr = _
    rw [interpretation]
    have vals := funext (keptBits q bz true)
    have lhs := congrArg (fun v => (askGate f).eval v) vals
    have e : f (lamp (signs (arrive s turns))) = bit false (signAt s 0) (signAt s 1) j := by
      unfold f; rw [back]; exact (oneHot (signs s) j).symm
    exact lhs.trans ((askTruth f (signs (arrive s turns))).trans
      (e.trans (keptBits p b false j).symm))
  intro k test
  exact (l.2.2.2.2.2 test).trans ((and_congr (Seeker.Return297.moves test agree).2 Iff.rfl).trans
    (r.2.2.2.2.2 test).symm)

/-- Any Boolean question on the initial heading can itself be asked directly
    after any finite sequence. Each accepting trial includes its final read. -/
theorem carriedTest (p : paid C hr x w s) (b : booked s) (turns : List Bool) (f : Fin 4 → Bool) :
    let u := (watched true (travel w turns)).append (ask (f ∘ (prev^[turns.length])))
    (InClass C gTwo x ⟨gTwo,u⟩ ↔ f (lamp (signs s)) = true) ∧
    (f (lamp (signs s)) = true → ∀ ε, Seeker.Price086.bill86 ε u = 3*ε) := by
  intro u
  obtain ⟨q,g,back⟩ := walk p turns
  have bz : booked (arrive s turns) := by unfold booked; rw [g]; exact b
  have r := reads q bz (f ∘ (prev^[turns.length]))
  change (_ ↔ f ((prev^[turns.length]) (lamp (signs (arrive s turns)))) = true) ∧
    (f ((prev^[turns.length]) (lamp (signs (arrive s turns)))) = true → _) at r
  rwa [back] at r

/-- Every nonconstant common question can be changed by varying either
    individual, at every fixed setting of the other one. -/
theorem needsBoth (p : paid C hr x w s) (b : booked s) (i : Bool) (F : Setting → Bool)
    (can : readable C hr x none F ∧ readable C hr x (some i) F)
    (a c : Setting) (different : F a ≠ F c) (fixed : Signs) :
    (∃ l r, F (fixed,l) ≠ F (fixed,r)) ∧ (∃ l r, F (l,fixed) ≠ F (r,fixed)) := by
  obtain ⟨f,acts⟩ := (exactly p b i F).1 can
  have reach : ∀ (t : Signs) (j : Fin 4),
      (∃ z : Signs, lamp (t,z) = j) ∧ (∃ z : Signs, lamp (z,t) = j) := by decide
  obtain ⟨⟨l,hl⟩,⟨m,hm⟩⟩ := reach fixed (lamp a)
  obtain ⟨⟨r,hr'⟩,⟨n,hn⟩⟩ := reach fixed (lamp c)
  rw [acts a,acts c] at different
  exact ⟨⟨l,r,by simpa only [acts,hl,hr'] using different⟩,
    ⟨m,n,by simpa only [acts,hm,hn] using different⟩⟩

end Astra.CommonRead316
