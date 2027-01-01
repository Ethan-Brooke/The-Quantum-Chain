/-
Copyright 2026 Ethan S. Brooke
Licensed under the Apache License, Version 2.0. See the file LICENSE.
Written with the language models Claude (Anthropic) and Codex (OpenAI) under the author's direction.
-/
import MinimalClauses1
import MinimalForms
import MinimalChain
import Mathlib.Data.ENNReal.Basic

/-!
**Nine sentences on distinctions and records, of the minimal page.** They are the sentences with which the wider program begins, and its label for them is B06.

In the chain the nine sentences are typed with a stack of definitions. Here the same typed sentences are written out word for word, in the first two parts, and they are proved of the minimal page. A distinction is a yes or no said of an object, and an object is a drawing with a side left open beside each output, taken with all that the two laws of the mark make one with it.

What stays given, as in the chain: which alignments are irreducibly joint is what the tie says; the price of a record is one; and the room is the number of places for records. This is a theorem of one drawn page. It says nothing of the world.
-/

set_option autoImplicit false

namespace Minimal.B06

/-! ## 1. Words, records, and what it is to draw, as typed in the chain -/

section Words
variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}

/-- a finite run of fragments, the first one first -/
inductive Word {Context : Type*} (Frag : Context → Context → Type*) : Context → Context → Type _
  | nil (g : Context) : Word Frag g g
  | cons {g h k : Context} (f : Frag g h) (w : Word Frag h k) : Word Frag g k

/-- a run that starts in `g`, with the context it ends in -/
abbrev WordFrom (Frag : Context → Context → Type*) (g : Context) : Type _ := Σ h : Context, Word Frag g h

/-- a run goes from one state to another when its steps do, one after another -/
def Executes (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop) : {g h : Context} → Word Frag g h → Raw g → Raw h → Prop
  | _, _, .nil _, x, z => x = z
  | _, _, .cons (g := g) (h := h) f w, x, z => ∃ y : Raw h, step g h f x y ∧ Executes step w y z

/-- what may follow a state: a run that goes from it, and that there is room for -/
def Cont (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop) (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal) (g : Context) (x : Raw g) (w : WordFrom Frag g) : Prop :=
  (∃ y : Raw w.1, Executes step w.2 x y) ∧ calibration g (resource g w) ≤ C g

/-- what a run keeps: what its fragments keep -/
def keptByFragments [∀ g, DecidableEq (Record g)] (keptFrag : (g h k : Context) → Frag h k → Finset (Record g)) (g : Context) : {h k : Context} → Word Frag h k → Finset (Record g)
  | _, _, .nil _ => ∅
  | _, _, .cons (g := h) (h := m) f w => keptFrag g h m f ∪ keptByFragments keptFrag g w

end Words

section Drawing
variable {D P Record : Type*} (maintained : P → Set Record) (sufficient : P → Set Record → D → Prop) (usesToRealize : P → D → Set Record → Prop)

/-- a protocol serves a family: for each member it keeps records sufficient for it, and uses them -/
def Serves (p : P) (S : Finset D) : Prop := ∀ d ∈ S, ∃ sigma : Set Record, sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma

/-- the records a family needs: those that every protocol serving it keeps -/
def sourceNeeds (S : Finset D) : Set Record := {a | ∀ p : P, Serves maintained sufficient usesToRealize p S → a ∈ maintained p}

/-- each distinction has one record, the same in every protocol, and a protocol draws the distinction exactly when it keeps that record -/
def OneRecordEach : Prop := ∃ recordOf : D → Set Record, ∀ (p : P) (d : D),
  (∃ sigma : Set Record, sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) ↔ recordOf d ⊆ maintained p

/-- every record kept is the record of something drawn -/
def EveryRecordIsDrawn (tested : D → Prop) : Prop := ∀ (p : P) (r : Record), r ∈ maintained p → ∃ S : Finset D, S.Nonempty ∧ (∀ d ∈ S, tested d) ∧
  Serves maintained sufficient usesToRealize p S ∧ r ∈ sourceNeeds maintained sufficient usesToRealize S

/-- a protocol draws exactly a family, among what is tested -/
def DrawsExactly (tested : D → Prop) (p : P) (S : Finset D) : Prop := Serves maintained sufficient usesToRealize p S ∧
  ∀ d : D, tested d → (∃ sigma : Set Record, sigma ⊆ maintained p ∧ sufficient p sigma d ∧ usesToRealize p d sigma) → d ∈ S

/-- every part of a family can be drawn alone -/
def EveryPartDrawnAlone (tested : D → Prop) (S0 : Finset D) : Prop := ∀ S : Finset D, S ⊆ S0 → ∃ q : P, DrawsExactly maintained sufficient usesToRealize tested q S

/-- the protocols that serve a family -/
def extensionalJoint (S : Finset D) : Set P := {p | Serves maintained sufficient usesToRealize p S}

end Drawing

/-- the least that a family can be had for -/
noncomputable def originalCost {D P R : Type*} (J : Finset D → Set P) (wholeResource : P → R) (calibration : R → NNReal) (S : Finset D) : ENNReal :=
  sInf {c : ENNReal | ∃ p ∈ J S, (calibration (wholeResource p) : ENNReal) = c}

section Tie
variable {X D Rec : Type*}

/-- the states that every kept record allows -/
def allowed (allows : Rec → X → Prop) (K : Finset Rec) : Set X := {x | ∀ r ∈ K, allows r x}
/-- no side: allowed states read it both ways -/
def NoSide (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec) (d : D) : Prop := (∃ x ∈ allowed allows K, reads d x = true) ∧ (∃ y ∈ allowed allows K, reads d y = false)
/-- a reading of the group alone -/
def ReadsOnly (reads : D → X → Bool) (S : Finset D) (q : X → Bool) : Prop := ∀ x y : X, (∀ e ∈ S, reads e x = reads e y) → q x = q y
def TellsApart (q : X → Bool) : Prop := ∃ x y : X, q x ≠ q y
def ReadingHeld (allows : Rec → X → Prop) (K : Finset Rec) (q : X → Bool) (b : Bool) : Prop := (allowed allows K).Nonempty ∧ ∀ x ∈ allowed allows K, q x = b
/-- **joint by the tie:** the group's reading is held, and every member is left with no side -/
def JointByTheTie (reads : D → X → Bool) (allows : Rec → X → Prop) (K : Finset Rec) (S : Finset D) (q : X → Bool) : Prop :=
  ReadsOnly reads S q ∧ TellsApart q ∧ (∃ b, ReadingHeld allows K q b) ∧ ∀ d ∈ S, NoSide reads allows K d

end Tie

/-! ## 2. The nine sentences, as typed in the chain -/

/-- a yes or no said of objects, one of those the context makes -/
abbrev TaskOn {O : Type*} (D : Set (O → Bool)) := {d : O → Bool // d ∈ D}

/-- an object, with the whole finite family of distinctions it carries, each of them marked there -/
structure AlignmentOn {O : Type*} (D : Set (O → Bool)) where
  carrier : O
  carried : Finset (TaskOn D)
  active : ∀ d ∈ carried, d.val carrier = true

section Sentences
variable {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*} [∀ g, DecidableEq (Record g)]
variable (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop) (resource : (g : Context) → WordFrom Frag g → R g)
variable (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal) {Obj : Context → Type*} (D : (g : Context) → Set (Obj g → Bool))
variable (protocols : (g : Context) → Set (WordFrom Frag g)) (J : (g : Context) → Finset (TaskOn (D g)) → Set {p // p ∈ protocols g})
variable (actualJoint : Set (Sigma fun g => AlignmentOn (D g))) (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
variable (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) → TaskOn (D g) → Prop)
variable (usesToRealize : (g : Context) → {p // p ∈ protocols g} → TaskOn (D g) → Set (Record g) → Prop)
variable (tested : (g : Context) → TaskOn (D g) → Prop) (epsilon : Context → ℝ)

/-- what a protocol keeps -/
abbrev keptByProtocol (g : Context) (p : {p // p ∈ protocols g}) : Set (Record g) := ↑(keptByFragments keptFrag g p.val.2)

/-- **1 to 4.** "The world is instantiated: distinctions are actually drawn, including irreducibly joint distinctions. For at least one actually instantiated irreducibly joint structural alignment o in its original
context Gamma, let S be its entire nonempty carried family. In addition to the original held-family bound kappa_Gamma(S) <= C_Gamma, there exist a whole protocol p in the unchanged original joint class J_Gamma(S)
and an original raw input x such that the same complete p belongs to Cont_Gamma(x). …" Said of an `o` and a `p` -/
def Sentences1To4 (o : Sigma fun g => AlignmentOn (D g)) (p : {p // p ∈ protocols o.1}) : Prop :=
  o ∈ actualJoint ∧ o.2.carried.Nonempty ∧
    originalCost (J o.1) (fun q : {p // p ∈ protocols o.1} => resource o.1 q.val) (calibration o.1) o.2.carried ≤ (C o.1 : ENNReal) ∧
    p ∈ J o.1 o.2.carried ∧ ∃ x : Raw o.1, Cont step resource calibration C o.1 x p.val

/-- **5.** "To draw a distinction is to keep its record: each distinction has one record, the same in every protocol, and a protocol draws the distinction exactly when it keeps that record." -/
def Sentence5 : Prop := ∀ g : Context, OneRecordEach (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g)

/-- **6.** "Every record a protocol keeps is the record of some tested distinction or family of tested distinctions, and is used for it." -/
def Sentence6 : Prop := ∀ g : Context, EveryRecordIsDrawn (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) (tested g)

/-- **7.** "Every process pays epsilon for each record it keeps, and nothing else, where epsilon is positive and fixed by the context." -/
def Sentence7 : Prop := ∀ g : Context, 0 < epsilon g ∧ ∀ w : WordFrom Frag g, (calibration g (resource g w) : ℝ) = epsilon g * ((keptByFragments keptFrag g w.2).card : ℝ)

/-- **8.** "In every context some protocol draws no distinction." -/
def Sentence8 : Prop := ∀ g : Context, ∃ q₀ : {p // p ∈ protocols g}, DrawsExactly (keptByProtocol protocols keptFrag g) (sufficient g) (usesToRealize g) (tested g) q₀ ∅

/-- **9.** "The occupant draws exactly its family, and every part of that family is drawn alone by some protocol." -/
def Sentence9 (o : Sigma fun g => AlignmentOn (D g)) (p : {p // p ∈ protocols o.1}) : Prop :=
  DrawsExactly (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) p o.2.carried ∧
    EveryPartDrawnAlone (keptByProtocol protocols keptFrag o.1) (sufficient o.1) (usesToRealize o.1) (tested o.1) o.2.carried

end Sentences

/-! ## 3. The minimal page, as such a world -/

open Minimal.Stages
open Simple (Bits turn)

variable [Movers]

/-- a fragment is one line of the page -/
inductive Fr : ℕ → ℕ → Type
  | line {g : ℕ} (ℓ : Line g (Movers.many (g + 1))) : Fr g g

/-- **a step:** the line is crossed. No record stops it; and a line that records does so where its output stands marked -/
def step : (g h : ℕ) → Fr g h → Page g → Page h → Prop
  | g, _, .line ℓ, x, y => y = cross (Movers.mv (g + 1)) ℓ x ∧ ¬ Stopped (Movers.mv (g + 1)) x.book ℓ ∧ ∀ o, ℓ = .record o → x.shows o = true

/-- a record's name: which ring, and which of its outputs -/
abbrev Rec : ℕ → Type := fun _ => ℕ × Bool
def recOf {g : ℕ} (o : Output g) : ℕ × Bool := (o.1.val, o.2)

/-- a line keeps the record that it makes, and the lines of rings and movers keep none -/
def keptFrag : (g h k : ℕ) → Fr h k → Finset (Rec g)
  | _, _, _, .line (.hold _) => ∅
  | _, _, _, .line (.record o) => {recOf o}

def resource (g : ℕ) (w : WordFrom Fr g) : Finset (ℕ × Bool) := keptByFragments (Record := Rec) keptFrag g w.2
/-- one for each record, and nothing else -/
def calibration (_ : ℕ) (s : Finset (ℕ × Bool)) : NNReal := s.card
/-- the room: the places there are for records -/
def room (g : ℕ) : NNReal := (2 * g : ℕ)
def protocols : (g : ℕ) → Set (WordFrom Fr g) := fun _ => Set.univ
abbrev Pr (g : ℕ) := {p : WordFrom Fr g // p ∈ protocols g}

/-- **what a page draws:** for each output that stands marked a mark, with a side left open beside it -/
def drawing {g : ℕ} (P : Page g) : Mark.Open := Mark.rowFrom 0 ((outputs g).map fun o => Mark.simple (P.shows o))
/-- **an object:** such a drawing, with all that the two laws make one with it -/
def Object (g : ℕ) := Quot fun P Q : Page g => Mark.Alike (drawing P) (drawing Q)
def object {g : ℕ} (P : Page g) : Object g := Quot.mk _ P

omit [Movers] in
/-- what the two laws make one reads alike, output by output -/
theorem one_object_reads_alike {g : ℕ} {P Q : Page g} (h : Mark.Alike (drawing P) (drawing Q)) (o : Output g) : P.shows o = Q.shows o := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem (mem_outputs o)
  let r : ℕ → Mark.Form := fun k => Mark.simple (decide (k = i))
  have sv : ∀ b, Mark.value (Mark.simple b) = b := by decide
  have one : ∀ P : Page g, Mark.value ((drawing P).filled r) = P.shows o := fun P => by
    have := Mark.row_reads id r ((outputs g).map fun o => Mark.simple (P.shows o)) 0
    rw [Mark.named_id] at this
    rw [Bool.eq_iff_iff, drawing, this]
    constructor
    · rintro ⟨j, hj, a, b⟩
      simp only [r, id, sv, zero_add, decide_eq_true_eq] at a
      subst a; simpa [sv, e] using b
    · intro h; exact ⟨i, by simpa using hi, by simp [r, sv], by simpa [sv, e] using h⟩
  rw [← one P, ← one Q, Mark.same_value (h r)]

/-- a distinction: an output, said of objects -/
def shown (g : ℕ) (o : Output g) : Object g → Bool := Quot.lift (fun P => P.shows o) fun _ _ h => one_object_reads_alike h o
/-- the context makes these, and no others -/
def D (g : ℕ) : Set (Object g → Bool) := Set.range (shown g)
def task {g : ℕ} (o : Output g) : TaskOn (D g) := ⟨shown g o, o, rfl⟩
noncomputable def outputOf {g : ℕ} (t : TaskOn (D g)) : Output g := t.2.choose
noncomputable instance (g : ℕ) : DecidableEq (TaskOn (D g)) := Classical.decEq _

/-- its own record is enough for a distinction, and it is the one used -/
def sufficient (g : ℕ) (_ : Pr g) (s : Set (Rec g)) (t : TaskOn (D g)) : Prop := recOf (outputOf t) ∈ s
def uses (g : ℕ) (_ : Pr g) (t : TaskOn (D g)) (s : Set (Rec g)) : Prop := s = {recOf (outputOf t)}
abbrev kept (g : ℕ) : Pr g → Set (Rec g) := keptByProtocol (Record := Rec) protocols keptFrag g
def J (g : ℕ) : Finset (TaskOn (D g)) → Set (Pr g) := extensionalJoint (kept g) (sufficient g) (uses g)

/-- the irreducibly joint alignments: whatever is carried, each distinction of it is joint by the tie over all the rings' own outputs -/
def actualJoint : Set (Sigma fun g => AlignmentOn (D g)) := {a | a.2.carried.Nonempty ∧ ∀ t ∈ a.2.carried,
  JointByTheTie (fun (p : Fin (a.1 + 1) × Bool) (x : Page a.1) => side p.2 (x.ring p.1)) (fun (t : TaskOn (D a.1)) x => t.1 (object x) = true) a.2.carried Finset.univ (fun x => t.1 (object x))}

/-- the page on which every output that is read stands marked, with a blank book -/
def seat (g : ℕ) : Page g := blank fun _ => (true, true)
omit [Movers] in
theorem seat_shows {g : ℕ} (o : Output g) : (seat g).shows o = true := by rw [Page.shows, seat, blank_reads]; rcases o with ⟨_, _ | _⟩ <;> rfl

/-- **the occupant:** it carries every distinction of its context -/
noncomputable def occupant (g : ℕ) : AlignmentOn (D g) where
  carrier := object (seat g)
  carried := Finset.univ.image task
  active := by intro t ht; obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 ht; exact seat_shows o

/-- to record a list of outputs, one after another -/
def recordAll {g : ℕ} : List (Output g) → Word Fr g g
  | [] => .nil g
  | o :: l => .cons (.line (.record o)) (recordAll l)
def pr {g : ℕ} (w : Word Fr g g) : Pr g := ⟨⟨g, w⟩, trivial⟩
/-- **its protocol:** every output is recorded -/
def whole (g : ℕ) : Pr g := pr (recordAll (outputs g))

/-! ## 4. The nine hold -/

omit [Movers] in
theorem recOf_injective {g : ℕ} : Function.Injective (recOf (g := g)) := fun a b h => by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext (Fin.ext h1) h2

theorem kept_recordAll {g : ℕ} (l : List (Output g)) : keptByFragments (Record := Rec) keptFrag g (recordAll (g := g) l) = (l.map recOf).toFinset := by
  induction l with
  | nil => rfl
  | cons o l ih => rw [recordAll, keptByFragments, ih, List.map_cons, List.toFinset_cons, Finset.insert_eq]; rfl

/-- a run in a context keeps records of that context's outputs, and of no others -/
theorem kept_are_outputs : ∀ {g h k : ℕ} (w : Word Fr h k), ∀ r ∈ keptByFragments (Record := Rec) keptFrag g w, ∃ o : Output h, recOf o = r
  | _, _, _, .nil _, r, hr => absurd hr (Finset.notMem_empty _)
  | _, _, _, .cons (.line (.hold _)) w, r, hr => kept_are_outputs w r (by simpa [keptByFragments, keptFrag] using hr)
  | _, _, _, .cons (.line (.record o)) w, r, hr => by
    rcases Finset.mem_union.1 hr with h | h
    · exact ⟨o, (Finset.mem_singleton.1 h).symm⟩
    · exact kept_are_outputs w r h

omit [Movers] in
theorem task_injective {g : ℕ} : Function.Injective (task (g := g)) := fun a b h => by
  by_contra hne
  let x : Page g := blank fun r => (decide ((r, false) = a), decide ((r, true) = a))
  have sh : ∀ o : Output g, x.shows o = decide (o = a) := fun o => by rw [Page.shows, blank_reads]; rcases o with ⟨r, _ | _⟩ <;> rfl
  have := congrFun (congrArg Subtype.val h) (object x)
  change x.shows a = x.shows b at this
  rw [sh, sh] at this; simp [Ne.symm hne] at this

omit [Movers] in
theorem task_outputOf {g : ℕ} (t : TaskOn (D g)) : task (outputOf t) = t := Subtype.ext t.2.choose_spec
omit [Movers] in
theorem outputOf_task {g : ℕ} (o : Output g) : outputOf (task o) = o := task_injective (task_outputOf _)
omit [Movers] in
theorem outputOf_injective {g : ℕ} : Function.Injective (outputOf (g := g)) := fun t t' h => by rw [← task_outputOf t, ← task_outputOf t', h]

theorem draws_iff {g : ℕ} (p : Pr g) (t : TaskOn (D g)) : (∃ s : Set (Rec g), s ⊆ kept g p ∧ sufficient g p s t ∧ uses g p t s) ↔ recOf (outputOf t) ∈ kept g p := by
  constructor
  · rintro ⟨s, h, h', _⟩; exact h h'
  · intro h; exact ⟨{recOf (outputOf t)}, by simpa using h, rfl, rfl⟩

theorem kept_pr {g : ℕ} (l : List (Output g)) (o : Output g) : recOf o ∈ kept g (pr (recordAll l)) ↔ o ∈ l := by
  show recOf o ∈ (↑(keptByFragments (Record := Rec) keptFrag g (recordAll l)) : Set (ℕ × Bool)) ↔ _
  rw [kept_recordAll, Finset.mem_coe, List.mem_toFinset, List.mem_map]
  exact ⟨fun ⟨a, ha, e⟩ => recOf_injective e ▸ ha, fun h => ⟨o, h, rfl⟩⟩

/-- whatever family is chosen, some protocol draws just that -/
theorem draws_exactly {g : ℕ} (S : Finset (TaskOn (D g))) : DrawsExactly (kept g) (sufficient g) (uses g) (fun _ => True) (pr (recordAll (S.image outputOf).toList)) S := by
  refine ⟨fun t ht => (draws_iff _ t).2 ((kept_pr _ _).2 ?_), fun t _ h => ?_⟩
  · rw [Finset.mem_toList]; exact Finset.mem_image_of_mem _ ht
  · have := (kept_pr _ _).1 ((draws_iff _ t).1 h)
    rw [Finset.mem_toList] at this
    obtain ⟨u, hu, e⟩ := Finset.mem_image.1 this
    exact outputOf_injective e ▸ hu

theorem it_draws_its_family (g : ℕ) : DrawsExactly (kept g) (sufficient g) (uses g) (fun _ => True) (whole g) (occupant g).carried :=
  ⟨fun t _ => (draws_iff _ t).2 ((kept_pr _ _).2 (mem_outputs _)), fun t _ _ => Finset.mem_image.2 ⟨outputOf t, Finset.mem_univ _, task_outputOf t⟩⟩

omit [Movers] in
/-- every ring of a page turned over leaves every reading as it was, and every ring's own outputs the other way about -/
theorem turned_over {g : ℕ} (P : Page g) : (∀ o, Page.shows ⟨fun a => turn^[2] (P.ring a), P.book⟩ o = P.shows o) ∧ ∀ (a : Fin (g + 1)) b, side b (turn^[2] (P.ring a)) = !side b (P.ring a) :=
  ⟨fun o => by rw [Page.shows, Minimal.no_reading_sees_a_turn_of_the_page 2 P]; rfl, fun a b => (by decide : ∀ (p : Place) b, side b (turn^[2] p) = !side b p) _ _⟩

omit [Movers] in
/-- **it is irreducibly joint:** what it carries is held, and no output of any ring has a side of its own -/
theorem it_is_irreducibly_joint (g : ℕ) (hg : 1 ≤ g) : (⟨g, occupant g⟩ : Sigma fun g => AlignmentOn (D g)) ∈ actualJoint := by
  refine ⟨⟨task (⟨0, hg⟩, false), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, fun t ht => ?_⟩
  obtain ⟨o, _, rfl⟩ := Finset.mem_image.1 ht
  have carried : ∀ z : Page g, (∀ o, z.shows o = true) → z ∈ allowed (fun (t : TaskOn (D g)) x => t.1 (object x) = true) (occupant g).carried := fun z hz s hs => by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hs; exact hz q
  refine ⟨fun a b e => ?_, ⟨seat g, blank fun _ => (false, false), ?_⟩, ⟨true, ⟨seat g, carried _ seat_shows⟩, fun z hz => hz _ ht⟩, fun p _ => ?_⟩
  · show a.shows o = b.shows o
    have : a.ring = b.ring := funext fun r => Prod.ext (e (r, false) (Finset.mem_univ _)) (e (r, true) (Finset.mem_univ _))
    rw [Page.shows, Page.shows, Page.reads, Page.reads, this]
  · show (seat g).shows o ≠ Page.shows (blank fun _ => (false, false)) o
    rw [seat_shows, Page.shows, blank_reads]; rcases o with ⟨_, _ | _⟩ <;> simp [side]
  · obtain ⟨k1, k2⟩ := turned_over (seat g)
    have over := carried ⟨fun a => turn^[2] ((seat g).ring a), (seat g).book⟩ fun o => (k1 o).trans (seat_shows o)
    cases e : side p.2 ((seat g).ring p.1)
    · exact ⟨⟨_, over, (k2 p.1 p.2).trans (by rw [e]; rfl)⟩, ⟨seat g, carried _ seat_shows, e⟩⟩
    · exact ⟨⟨seat g, carried _ seat_shows, e⟩, ⟨_, over, (k2 p.1 p.2).trans (by rw [e]; rfl)⟩⟩

/-- outputs that stand marked can be recorded, one after another -/
theorem records_go {g : ℕ} (l : List (Output g)) : ∀ x : Page g, (∀ o ∈ l, x.shows o = true) → ∃ y, Executes step (recordAll l) x y := by
  induction l with
  | nil => exact fun x _ => ⟨x, rfl⟩
  | cons o l ih =>
    intro x h
    have ho := h o List.mem_cons_self
    have e : (cross (Movers.mv (g + 1)) (.record o) x).ring = x.ring := by
      rw [cross, if_neg (by simp [Stopped])]; split <;> rfl
    obtain ⟨y, hy⟩ := ih (cross (Movers.mv (g + 1)) (.record o) x) fun o' h' => by rw [Page.shows, Page.reads, e]; exact h o' (List.mem_cons_of_mem _ h')
    exact ⟨y, _, ⟨rfl, by simp [Stopped], fun o' h' => by cases h'; exact ho⟩, hy⟩

theorem the_whole_costs (g : ℕ) : calibration g (resource g (whole g).val) = room g := by
  show ((keptByFragments (Record := Rec) keptFrag g (recordAll (outputs g))).card : NNReal) = _
  rw [kept_recordAll, show ((outputs g).map recOf).toFinset = Finset.univ.image recOf by ext r; rw [List.mem_toFinset, List.mem_map, Finset.mem_image]; exact ⟨fun ⟨a, _, e⟩ => ⟨a, Finset.mem_univ _, e⟩, fun ⟨a, _, e⟩ => ⟨a, mem_outputs a, e⟩⟩, Finset.card_image_of_injective _ recOf_injective, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, room, mul_comm]

/-- **The nine sentences are theorems of the minimal page,** for one ring that is read or more. The occupant is the one that carries every output, and its protocol records them all -/
theorem the_nine (n : ℕ) (hn : 1 ≤ n) :
    Sentences1To4 step resource calibration room D protocols J actualJoint ⟨n, occupant n⟩ (whole n) ∧
    Sentence5 D protocols keptFrag sufficient uses ∧
    Sentence6 D protocols keptFrag sufficient uses (fun _ _ => True) ∧
    Sentence7 resource calibration keptFrag (fun _ => 1) ∧
    Sentence8 D protocols keptFrag sufficient uses (fun _ _ => True) ∧
    Sentence9 D protocols keptFrag sufficient uses (fun _ _ => True) ⟨n, occupant n⟩ (whole n) := by
  have hJ : whole n ∈ J n (occupant n).carried := (it_draws_its_family n).1
  refine ⟨⟨it_is_irreducibly_joint n hn, (it_is_irreducibly_joint n hn).1, ?_, hJ, seat n, records_go _ _ fun o _ => seat_shows o, (the_whole_costs n).le⟩, fun g => ?_, fun g p r hr => ?_,
    fun g => ⟨one_pos, fun w => ?_⟩, fun g => ⟨_, draws_exactly (∅ : Finset (TaskOn (D g)))⟩, it_draws_its_family n, fun S _ => ⟨_, draws_exactly S⟩⟩
  · exact le_trans (sInf_le ⟨whole n, hJ, rfl⟩) (ENNReal.coe_le_coe.2 (the_whole_costs n).le)
  · exact ⟨fun t => {recOf (outputOf t)}, fun p t => (draws_iff p t).trans Set.singleton_subset_iff.symm⟩
  · obtain ⟨o, rfl⟩ := kept_are_outputs p.val.2 r hr
    refine ⟨{task o}, Finset.singleton_nonempty _, fun _ _ => trivial, fun t ht => ?_, fun q hq => ?_⟩
    · rw [Finset.mem_singleton.1 ht]; exact (draws_iff p _).2 (by rw [outputOf_task]; exact hr)
    · have := (draws_iff q _).1 (hq _ (Finset.mem_singleton_self _)); rwa [outputOf_task] at this
  · rw [one_mul]; exact NNReal.coe_natCast _

/-! ## 5. The bill is the book, and what is recorded stays -/

/-- what a page shows at a record's name -/
def shownAt {g : ℕ} (P : Page g) (r : ℕ × Bool) : Bool := if h : r.1 < g then P.shows (⟨r.1, h⟩, r.2) else false

omit [Movers] in
theorem shownAt_recOf {g : ℕ} (P : Page g) (o : Output g) : shownAt P (recOf o) = P.shows o := dif_pos (c := o.1.val < g) o.1.2

/-- **a run that goes writes just what it keeps, and what was written still reads as it did** -/
theorem what_a_run_leaves : ∀ {g h k : ℕ} (w : Word Fr g h) (x : Page g) (y : Page h), Executes step w x y →
    y.book.image recOf = x.book.image recOf ∪ keptByFragments (Record := Rec) keptFrag k w ∧ ∀ r ∈ x.book.image recOf, shownAt y r = shownAt x r
  | _, _, _, .nil _, x, y, e => by subst e; exact ⟨(Finset.union_empty _).symm, fun _ _ => rfl⟩
  | g, _, k, .cons (.line ℓ) w, x, y, e => by
    obtain ⟨z, ⟨rfl, hs, hr⟩, e2⟩ := e
    obtain ⟨b, s⟩ := what_a_run_leaves (k := k) w _ y e2
    have grow : x.book.image recOf ⊆ (cross (Movers.mv (g + 1)) ℓ x).book.image recOf := Finset.image_subset_image (book_cross _ ℓ x)
    have here : (cross (Movers.mv (g + 1)) ℓ x).book.image recOf = x.book.image recOf ∪ keptFrag k g g (.line ℓ) := by
      cases ℓ with
      | hold s => rw [cross, if_neg hs]; exact (Finset.union_empty _).symm
      | record o => rw [cross, if_neg hs]; simp only [hr o rfl, if_true, Finset.image_insert]; rw [Finset.insert_eq, Finset.union_comm]; rfl
    refine ⟨by rw [b, here, Finset.union_assoc]; rfl, fun r h => (s r (grow h)).trans ?_⟩
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.1 h
    rw [shownAt_recOf, shownAt_recOf]
    exact side_stays_once (Movers.mv (g + 1)) ℓ x o ho

/-- **the bill of a run from a blank book is the number of records that stand at its end** -/
theorem the_bill_is_the_book {g : ℕ} (w : Word Fr g g) (x y : Page g) (h : x.book = ∅) (e : Executes step w x y) : calibration g (resource g ⟨g, w⟩) = y.book.card := by
  have := (what_a_run_leaves (k := g) w x y e).1
  rw [h, Finset.image_empty, Finset.empty_union] at this
  show ((keptByFragments (Record := Rec) keptFrag g w).card : NNReal) = _
  rw [← this, Finset.card_image_of_injective _ recOf_injective]

/-- **and a tenth sentence:** "A process that keeps no record changes nothing that is recorded." It needs no such condition here: no process does. After any run, a distinction that an earlier run recorded reads as it did -/
theorem nothing_recorded_is_changed {g : ℕ} (V W : Word Fr g g) (x₀ x y : Page g) (h1 : Executes step V x₀ x) (h2 : Executes step W x y) (t : TaskOn (D g))
    (ht : recOf (outputOf t) ∈ keptByFragments (Record := Rec) keptFrag g V) : t.1 (object y) = t.1 (object x) := by
  have m : recOf (outputOf t) ∈ x.book.image recOf := by rw [(what_a_run_leaves (k := g) V x₀ x h1).1]; exact Finset.mem_union_right _ ht
  have := (what_a_run_leaves (k := g) W x y h2).2 _ m
  rw [shownAt_recOf, shownAt_recOf] at this
  rw [← task_outputOf t]; exact this

/-- **a run goes from every page with a blank book exactly when it keeps no record** -/
theorem goes_from_every_page_exactly_when_it_keeps_nothing : ∀ {g h : ℕ} (k : ℕ) (w : Word Fr g h), (∀ x : Page g, x.book = ∅ → ∃ y, Executes step w x y) ↔ keptByFragments (Record := Rec) keptFrag k w = ∅
  | _, _, _, .nil _ => ⟨fun _ => rfl, fun _ x _ => ⟨x, rfl⟩⟩
  | g, _, k, .cons (.line (.hold s)) w => by
    rw [show keptByFragments (Record := Rec) keptFrag k (.cons (.line (.hold s)) w) = keptByFragments (Record := Rec) keptFrag k w from Finset.empty_union _, ← goes_from_every_page_exactly_when_it_keeps_nothing k w]
    have free : ∀ x : Page g, x.book = ∅ → ¬ Stopped (Movers.mv (g + 1)) x.book (.hold s) := fun x h => by rw [h]; exact nothing_is_stopped _ _
    have does : ∀ x : Page g, x.book = ∅ → cross (Movers.mv (g + 1)) (.hold s) x = { x with ring := Simple.step (Movers.mv (g + 1)) s x.ring } := fun x h => by rw [cross, if_neg (free x h)]
    constructor
    · intro H z hz
      obtain ⟨j, hj⟩ := a_step_comes_home (Movers.mv (g + 1)) s
      let x : Page g := { z with ring := (Simple.step (Movers.mv (g + 1)) s)^[j] z.ring }
      have xz : cross (Movers.mv (g + 1)) (.hold s) x = z := by
        rw [does x hz]; ext1
        · show Simple.step (Movers.mv (g + 1)) s ((Simple.step (Movers.mv (g + 1)) s)^[j] z.ring) = z.ring
          exact (Function.iterate_succ_apply' (Simple.step (Movers.mv (g + 1)) s) j z.ring).symm.trans ((Function.iterate_succ_apply _ j z.ring).trans (hj _))
        · rfl
      obtain ⟨y, z', ⟨e, _, _⟩, e2⟩ := H x hz
      exact ⟨y, by rw [← xz, ← e]; exact e2⟩
    · intro H x hx
      obtain ⟨y, hy⟩ := H (cross (Movers.mv (g + 1)) (.hold s) x) (by rw [does x hx]; exact hx)
      exact ⟨y, _, ⟨rfl, free x hx, fun o e => by cases e⟩, hy⟩
  | g, _, k, .cons (.line (.record o)) w => by
    constructor
    · intro H
      obtain ⟨_, _, ⟨_, _, m⟩, _⟩ := H (blank fun _ => (false, false)) rfl
      have := m o rfl
      rw [Page.shows, blank_reads] at this; rcases o with ⟨_, _ | _⟩ <;> exact absurd this (by simp [side])
    · intro H
      exact absurd (H ▸ Finset.mem_union_left _ (Finset.mem_singleton_self (recOf o)) : recOf o ∈ (∅ : Finset (ℕ × Bool))) (Finset.notMem_empty _)

end Minimal.B06

#print axioms Minimal.B06.the_nine
#print axioms Minimal.B06.the_bill_is_the_book
#print axioms Minimal.B06.nothing_recorded_is_changed
#print axioms Minimal.B06.goes_from_every_page_exactly_when_it_keeps_nothing
