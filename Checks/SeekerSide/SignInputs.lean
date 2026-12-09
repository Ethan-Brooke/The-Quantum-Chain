import JointTicks

set_option autoImplicit false
open APFPaper1.Continuation APFPaper6 APFPaper6.TurnRule3
namespace APFOne.SignInputs

/-- The complete profile of named original readings on this object, before a new test. -/
def listed {g : Ctx} (x : St g) : Dist g → Bool := fun d => d.val x

/-- The grid's recorded addresses and the marks part determine this entire
profile. The incoming grid amplitudes are free to differ. -/
theorem listed_of_books_and_marks {g : Ctx} {x y : St g}
    (book : x.1.1 = y.1.1) (marks : x.2 = y.2) : listed x = listed y := by
  funext d
  rcases d with ⟨_,⟨r,rfl⟩ | ⟨i,rfl⟩⟩
  · cases r with
    | inl r => exact congrFun book _
    | inr r => exact congrFun book _
  · exact congrArg (APFMark.Inside.sideAt g.2.dims g.2.content i) marks

theorem listed_at_input_and_arrival (a b : Bool) :
    listed (JointTicks.start a) = listed (JointTicks.start b) ∧
    listed (JointTicks.arrived a) = listed (JointTicks.arrived b) :=
  ⟨listed_of_books_and_marks rfl rfl,listed_of_books_and_marks rfl rfl⟩

/-- On the two actual preparations, a prescribed label is a function of
the original simultaneous readings exactly when that label is constant.
The decoder may use every original reading, hence any subset as well. -/
theorem labels_from_current_readings (label : Bool → Bool) :
    (∃ F : (Dist gTwo → Bool) → Bool, ∀ b, F (listed (JointTicks.start b)) = label b) ↔
      label true = label false := by
  constructor
  · rintro ⟨F,h⟩
    exact (h true).symm.trans ((congrArg F (listed_at_input_and_arrival true false).1).trans (h false))
  · intro e
    refine ⟨fun _ => label false,?_⟩
    intro b
    cases b with
    | false => rfl
    | true => exact e.symm

/-- This is the existing six-tick full word's actual budgeted admission,
read as a Boolean on the full B01 quotient. -/
noncomputable def admissionBit (C : NNReal) :
    APFB01.PhysicalState (InClass C gTwo) → Bool := by
  classical
  refine Quot.lift (fun x => decide (InClass C gTwo x JointTicks.asProtocol.val)) ?_
  intro x y h
  change InClass C gTwo x = InClass C gTwo y at h
  rw [h]

theorem admission_on_inputs (C : NNReal) (hc : 1 ≤ C) (b : Bool) :
    admissionBit C (APFB01.physicalClass (InClass C gTwo) (JointTicks.start b)) = b := by
  classical
  change decide (InClass C gTwo (JointTicks.start b) JointTicks.asProtocol.val) = b
  cases b <;> simp [JointTicks.sign_selects_service C hc]

theorem physically_different (C : NNReal) (hc : 1 ≤ C) :
    APFB01.physicalClass (InClass C gTwo) (JointTicks.start true) ≠
    APFB01.physicalClass (InClass C gTwo) (JointTicks.start false) := by
  intro eq
  exact Bool.noConfusion ((admission_on_inputs C hc true).symm.trans
    ((congrArg (admissionBit C) eq).trans (admission_on_inputs C hc false)))

theorem all_original_tasks_agree (C : NNReal) (hr : Respects C)
    (t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo)) (a b : Bool) :
    t.val (APFB01.physicalClass (InClass C gTwo) (JointTicks.start a)) =
    t.val (APFB01.physicalClass (InClass C gTwo) (JointTicks.start b)) :=
  congrFun (listed_at_input_and_arrival a b).1 (Retarget.tasks C hr gTwo t)

/-- No original task has even the restriction of the six-tick physical
admission predicate to the two inputs. This includes every carried task. -/
theorem no_task_reproduces_sign (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    ¬ ∃ t : APFB06.Task (InClass C gTwo) (Retarget.domain C hr gTwo),
      ∀ b, t.val (APFB01.physicalClass (InClass C gTwo) (JointTicks.start b)) =
        admissionBit C (APFB01.physicalClass (InClass C gTwo) (JointTicks.start b)) := by
  rintro ⟨t,h⟩
  have e := all_original_tasks_agree C hr t true false
  rw [h true,h false,admission_on_inputs C hc true,admission_on_inputs C hc false] at e
  exact Bool.noConfusion e

/-- Sharp boundary between a well-defined physical effect and a named
B06 distinction in this interpreter, with its original record address. -/
theorem absent_from_domain_and_records (C : NNReal) (hc : 1 ≤ C) (hr : Respects C) :
    admissionBit C ∉ Retarget.domain C hr gTwo ∧
    ∀ r : Rec gTwo, ¬ Reads gTwo r (fun x => admissionBit C
      (APFB01.physicalClass (InClass C gTwo) x)) := by
  constructor
  · intro member
    exact no_task_reproduces_sign C hc hr ⟨⟨_,member⟩,fun _ => rfl⟩
  · intro r read
    let f := fun x => admissionBit C (APFB01.physicalClass (InClass C gTwo) x)
    have native : Delta gTwo f := by
      rcases read with ⟨d,e,_⟩ | ⟨i,e,_⟩
      · exact Or.inl ⟨d,e⟩
      · exact Or.inr ⟨i,e⟩
    exact no_task_reproduces_sign C hc hr ⟨(Retarget.tasks C hr gTwo).symm ⟨f,native⟩,fun _ => rfl⟩

#print axioms listed_of_books_and_marks
#print axioms listed_at_input_and_arrival
#print axioms labels_from_current_readings
#print axioms admission_on_inputs
#print axioms physically_different
#print axioms all_original_tasks_agree
#print axioms no_task_reproduces_sign
#print axioms absent_from_domain_and_records
end APFOne.SignInputs
