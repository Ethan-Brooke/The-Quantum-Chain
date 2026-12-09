import Mathlib.Data.Bool.Basic

set_option autoImplicit false

namespace LawsOfForm

inductive Form where
  | blank : Form
  | cross : Form → Form
  | beside : Form → Form → Form
  deriving DecidableEq, Repr

def marked : Form := Form.cross Form.blank

def normal : Bool → Form
  | false => Form.blank
  | true => marked

def value : Form → Bool
  | .blank => false
  | .cross a => !(value a)
  | .beside a b => value a || value b

inductive ArrangementEq : Form → Form → Prop where
  | refl (a : Form) : ArrangementEq a a
  | symm {a b : Form} : ArrangementEq a b → ArrangementEq b a
  | trans {a b c : Form} : ArrangementEq a b → ArrangementEq b c → ArrangementEq a c
  | assoc (a b c : Form) : ArrangementEq (.beside (.beside a b) c) (.beside a (.beside b c))
  | comm (a b : Form) : ArrangementEq (.beside a b) (.beside b a)
  | unit (a : Form) : ArrangementEq (.beside .blank a) a
  | cross {a b : Form} : ArrangementEq a b → ArrangementEq (.cross a) (.cross b)
  | left {a b : Form} (c : Form) : ArrangementEq a b → ArrangementEq (.beside a c) (.beside b c)
  | right (a : Form) {b c : Form} : ArrangementEq b c → ArrangementEq (.beside a b) (.beside a c)

inductive Simplifies : Form → Form → Prop where
  | refl (a : Form) : Simplifies a a
  | trans {a b c : Form} : Simplifies a b → Simplifies b c → Simplifies a c
  | arrangement {a b : Form} : ArrangementEq a b → Simplifies a b
  | number : Simplifies (.beside marked marked) marked
  | order : Simplifies (.cross marked) .blank
  | cross {a b : Form} : Simplifies a b → Simplifies (.cross a) (.cross b)
  | left {a b : Form} (c : Form) : Simplifies a b → Simplifies (.beside a c) (.beside b c)
  | right (a : Form) {b c : Form} : Simplifies b c → Simplifies (.beside a b) (.beside a c)

inductive Calculates : Form → Form → Prop where
  | simplify {a b : Form} : Simplifies a b → Calculates a b
  | symm {a b : Form} : Calculates a b → Calculates b a
  | trans {a b c : Form} : Calculates a b → Calculates b c → Calculates a c

end LawsOfForm
