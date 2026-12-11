/-
APF Foundation Ledger — theorem node DRAFT (session EthanBrooke-01WrrBvu, 2026-11-25; not gated, not reviewed)
name: APFPaper1_Enforce_a_distinction_that_no_free_protocol_maintains_is_turned_over_by_some_perturbation_and_what_maintains_it_moves
title: If to maintain a distinction against the admissible perturbations is to keep a record, and some protocol keeps none and changes no side, then some admissible perturbation turns the distinction over at a held state, and every protocol that maintains it leaves the state elsewhere than the perturbation alone does
inputs_revision: 2026-11-20.2
mathlib_rev: 0df444a360eaa60ab8c11dca51a86af692955474
source: the author's direction of 2026-11-25, 16:22 Pacific time ("Let’s derive motion - ruling is not
 needed."). Paper 1 Supplement v9.28 (sha256 f9e2d9819305a6888c299ba9eb35d1d440f66387898899e5692dc50f60b0f9d2,
 read from Google Drive on 2026-11-25): line 1750, a physical distinction is a separator "for which there
 exists a finite admissible enforcement protocol maintaining the separated alternatives against admissible
 perturbations."; lines 1756 and 1758, the cost of a distinction task with "its stated resolution,
 perturbations and duration" is the least bill over "the admitted protocol class", and "The physical cost
 domain considered here requires a nonempty class and $0<\kappa_\Gamma(d)<\infty$."; line 1896, "the
 do-nothing protocol connects $a$ to $a$ with $\mathrm{cost}=0$". FOUNDATION_INPUTS at revision 2026-11-20.2:
 B02, "A distinction is a finite, enforceable separator of continuation profiles."; B06, "To draw a
 distinction is to keep its record", "In every context some protocol draws no distinction.", "A process that
 keeps no record costs nothing. A process that keeps no record changes nothing that is recorded."; and B03
 as that file keeps it, a derived statement, "Physical distinctions carry positive admissibility cost."
consumes_inputs: none as a declared form. NO DECLARED FORM OF B02, B03 OR B06 SAYS WHAT IT IS TO MAINTAIN A
 DISTINCTION AGAINST PERTURBATIONS, and none is used here.
named_hypotheses: hdraw, that every protocol which maintains the distinction against the perturbations keeps
 a record; this is B06's "To draw a distinction is to keep its record" with "to draw" read as the
 Supplement's line 1750 reads "enforceable". hfree and hfreeAll, that a protocol which keeps no record
 changes no side; this is B06's last sentence said of the side of the distinction. Both are written out in
 each theorem that uses them.
statement: (what_keeps_no_record_does_not_maintain) under hdraw a protocol that keeps no record does not
 maintain the distinction. (some_perturbation_turns_the_side_over) if that protocol also changes no side,
 some perturbation of the class turns the side over at some held state. (something_moves) at that state the
 perturbation leaves the state elsewhere than it was, and every protocol that maintains the distinction
 ends on the side the state was on and elsewhere than the perturbation alone leaves it.
 (holding_costs_exactly_when_some_perturbation_turns_the_side_over) where what keeps no record changes no
 side and some protocol keeps none: hdraw holds exactly when some perturbation of the class turns the side
 over at a held state. (where_nothing_turns_a_side_over_what_keeps_no_record_maintains_it) where no
 perturbation turns the side over at a held state, a protocol that changes no side maintains it.
 (the_state_after_the_perturbation_still_holds_the_side_before) for a protocol that answers after the
 perturbation: two held states that perturbations of the class take to one state are on the same side.
 (a_state_whose_side_was_turned_is_not_a_held_state) so where "nothing happens" is in the class, a state
 whose side a perturbation has turned is not a held state.
 (a_response_that_turns_the_side_over_maintains_it_where_it_is_always_turned_over,
 where_the_side_is_always_turned_over_doing_nothing_does_not_maintain_it) where the one perturbation turns
 the side over at every state, every response that turns it over maintains it, and doing nothing does not.
 (Witness.the_second_protocol_maintains, Witness.doing_nothing_does_not_maintain,
 Witness.to_maintain_is_to_keep_a_record, Witness.what_keeps_no_record_changes_no_side,
 Witness.in_the_witness_world_something_moves) in the world of a fact and its record every hypothesis
 holds, and something moves. (Witness.the_response_settles_and_the_perturbation_undoes_itself) in that
 world the response gives the same taken twice as taken once and sends two states to one, and the
 perturbation undoes itself.
reading: motion from cost. If to hold a distinction is to keep a record, then doing nothing does not hold
 it; doing nothing changes no side, so it can fail only where something turns the distinction over; and
 what holds the distinction must then leave the state on the side it was on. With B06's last sentence the
 two are one: holding costs exactly when something can turn the distinction over. The hypotheses give
 motion and do not choose its kind: a response that settles (the witness), one that undoes itself, and the
 quarter turn (both by the always-turned-over case, with the theorems of pass 183) each meet them somewhere.
not_claimed: that the declared forms of B02, B03 or B06 give hdraw: this seat's world of 2026-11-14 in
 which nothing moves met the declared forms as they stood then, and by
 where_nothing_turns_a_side_over_what_keeps_no_record_maintains_it a world in which nothing is turned over
 cannot meet hdraw. That "to draw" in B06 is "to maintain against the admissible perturbations": it is
 taken here as the meaning, from the Supplement's definition; the Supplement also says, line 1919, "Holding
 a structural alignment costs nothing once it is instantiated; moving between two admissible alignments is
 what gets charged." That a perturbation is a process of the context, or what it costs. Sentence IV of
 NOTE_derivation_pass_35_2026-11-13, either part, said of every record. A step that keeps no record and can
 be undone. Anything about the original process, its task, J or its bill. Anything continuous.
-/
import Definitions.Def_APFPaper1_Enforce_MaintainsAgainst

set_option autoImplicit false
namespace APFPaper1.Enforce

theorem what_keeps_no_record_does_not_maintain {X P : Type*} (pert : Set (X → X)) (held : X → Prop)
    (d : X → Bool) (after : P → (X → X) → X → X) (keeps : P → Prop)
    (hdraw : ∀ p, MaintainsAgainst pert held d (after p) → keeps p)
    (n : P) (hn : ¬ keeps n) : ¬ MaintainsAgainst pert held d (after n) :=
  fun h => hn (hdraw n h)

theorem some_perturbation_turns_the_side_over {X P : Type*} (pert : Set (X → X)) (held : X → Prop)
    (d : X → Bool) (after : P → (X → X) → X → X) (keeps : P → Prop)
    (hdraw : ∀ p, MaintainsAgainst pert held d (after p) → keeps p)
    (n : P) (hn : ¬ keeps n) (hfree : ∀ t x, d (after n t x) = d (t x)) :
    ∃ t ∈ pert, ∃ x, held x ∧ d (t x) ≠ d x := by
  by_contra hno
  apply what_keeps_no_record_does_not_maintain pert held d after keeps hdraw n hn
  intro t ht x hx
  rw [hfree]
  by_contra hne
  exact hno ⟨t, ht, x, hx, hne⟩

theorem something_moves {X P : Type*} (pert : Set (X → X)) (held : X → Prop)
    (d : X → Bool) (after : P → (X → X) → X → X) (keeps : P → Prop)
    (hdraw : ∀ p, MaintainsAgainst pert held d (after p) → keeps p)
    (n : P) (hn : ¬ keeps n) (hfree : ∀ t x, d (after n t x) = d (t x))
    (p : P) (hp : MaintainsAgainst pert held d (after p)) :
    ∃ t ∈ pert, ∃ x, held x ∧ d (t x) ≠ d x ∧ t x ≠ x ∧ d (after p t x) = d x ∧
      after p t x ≠ t x := by
  obtain ⟨t, ht, x, hx, hne⟩ :=
    some_perturbation_turns_the_side_over pert held d after keeps hdraw n hn hfree
  refine ⟨t, ht, x, hx, hne, fun h => hne (by rw [h]), hp t ht x hx, fun h => ?_⟩
  apply hne
  rw [← h]
  exact hp t ht x hx

theorem holding_costs_exactly_when_some_perturbation_turns_the_side_over {X P : Type*}
    (pert : Set (X → X)) (held : X → Prop) (d : X → Bool) (after : P → (X → X) → X → X)
    (keeps : P → Prop)
    (hfreeAll : ∀ q, ¬ keeps q → ∀ t x, d (after q t x) = d (t x))
    (n : P) (hn : ¬ keeps n) :
    (∀ p, MaintainsAgainst pert held d (after p) → keeps p) ↔
      ∃ t ∈ pert, ∃ x, held x ∧ d (t x) ≠ d x := by
  constructor
  · intro hdraw
    exact some_perturbation_turns_the_side_over pert held d after keeps hdraw n hn (hfreeAll n hn)
  · rintro ⟨t, ht, x, hx, hne⟩ p hp
    by_contra hk
    apply hne
    rw [← hfreeAll p hk t x]
    exact hp t ht x hx

theorem where_nothing_turns_a_side_over_what_keeps_no_record_maintains_it {X P : Type*}
    (pert : Set (X → X)) (held : X → Prop) (d : X → Bool) (after : P → (X → X) → X → X)
    (n : P) (hfree : ∀ t x, d (after n t x) = d (t x))
    (hnone : ∀ t ∈ pert, ∀ x, held x → d (t x) = d x) :
    MaintainsAgainst pert held d (after n) := by
  intro t ht x hx
  rw [hfree]
  exact hnone t ht x hx

theorem the_state_after_the_perturbation_still_holds_the_side_before {X : Type*}
    (pert : Set (X → X)) (held : X → Prop) (d : X → Bool) (resp : X → X)
    (h : MaintainsAgainst pert held d (fun t x => resp (t x)))
    (t t' : X → X) (ht : t ∈ pert) (ht' : t' ∈ pert) (x x' : X) (hx : held x) (hx' : held x')
    (e : t x = t' x') : d x = d x' := by
  have h1 : d (resp (t x)) = d x := h t ht x hx
  have h2 : d (resp (t' x')) = d x' := h t' ht' x' hx'
  rw [← h1, ← h2, e]

theorem a_state_whose_side_was_turned_is_not_a_held_state {X : Type*}
    (pert : Set (X → X)) (held : X → Prop) (d : X → Bool) (resp : X → X)
    (h : MaintainsAgainst pert held d (fun t x => resp (t x)))
    (hid : (fun x : X => x) ∈ pert) (t : X → X) (ht : t ∈ pert) (x : X) (hx : held x)
    (hne : d (t x) ≠ d x) : ¬ held (t x) := by
  intro hheld
  apply hne
  exact (the_state_after_the_perturbation_still_holds_the_side_before pert held d resp h
    t (fun x => x) ht hid x (t x) hx hheld rfl).symm

theorem a_response_that_turns_the_side_over_maintains_it_where_it_is_always_turned_over {X : Type*}
    (d : X → Bool) (t0 : X → X) (hthreat : ∀ x, d (t0 x) = !(d x))
    (resp : X → X) (hresp : ∀ y, d (resp y) = !(d y)) :
    MaintainsAgainst {t0} (fun _ => True) d (fun t x => resp (t x)) := by
  intro t ht x _
  have ht' : t = t0 := ht
  subst ht'
  show d (resp (t x)) = d x
  rw [hresp, hthreat, Bool.not_not]

theorem where_the_side_is_always_turned_over_doing_nothing_does_not_maintain_it {X : Type*}
    (d : X → Bool) (t0 : X → X) (hthreat : ∀ x, d (t0 x) = !(d x)) (x0 : X) :
    ¬ MaintainsAgainst {t0} (fun _ => True) d (fun t x => t x) := by
  intro h
  have h1 : d (t0 x0) = d x0 := h t0 rfl x0 trivial
  rw [hthreat] at h1
  revert h1
  cases d x0 <;> decide

namespace Witness

theorem the_second_protocol_maintains : MaintainsAgainst pert held side (after true) := by
  rintro t ht ⟨a, b⟩ hx
  have hab : a = b := hx
  subst hab
  rcases ht with rfl | rfl
  · rfl
  · rfl

theorem doing_nothing_does_not_maintain : ¬ MaintainsAgainst pert held side (after false) := by
  intro h
  have h1 := h (fun z => (!z.1, z.2)) (Or.inr rfl) (true, true) rfl
  exact Bool.noConfusion h1

theorem to_maintain_is_to_keep_a_record :
    ∀ q, MaintainsAgainst pert held side (after q) → keeps q := by
  intro q hq
  cases q with
  | false => exact absurd hq doing_nothing_does_not_maintain
  | true => rfl

theorem what_keeps_no_record_changes_no_side :
    ∀ q, ¬ keeps q → ∀ (t : St → St) (z : St), side (after q t z) = side (t z) := by
  intro q hq t z
  cases q with
  | false => rfl
  | true => exact absurd rfl hq

theorem the_response_settles_and_the_perturbation_undoes_itself :
    (∀ z : St, after true (fun y => y) (after true (fun y => y) z) = after true (fun y => y) z) ∧
      (∀ z : St, (fun y : St => (!y.1, y.2)) ((fun y : St => (!y.1, y.2)) z) = z) ∧
      ¬ Function.Injective (after true (fun y => y)) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · rintro ⟨a, b⟩
    show ((!!a), b) = (a, b)
    rw [Bool.not_not]
  · intro hinj
    have h : after true (fun y => y) (true, true) = after true (fun y => y) (false, true) := rfl
    exact Bool.noConfusion (congrArg Prod.fst (hinj h))

theorem in_the_witness_world_something_moves :
    ∃ t ∈ pert, ∃ x, held x ∧ side (t x) ≠ side x ∧ t x ≠ x ∧ side (after true t x) = side x ∧
      after true t x ≠ t x :=
  something_moves pert held side after keeps to_maintain_is_to_keep_a_record false
    (fun h => Bool.noConfusion h) (fun _ _ => rfl) true the_second_protocol_maintains

end Witness

end APFPaper1.Enforce
