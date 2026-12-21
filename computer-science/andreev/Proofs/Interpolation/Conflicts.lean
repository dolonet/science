import TableCompleteness

namespace Andreev.Bit

/-- Two undirected partial matchings on the same vertex set. -/
structure Conflicts {E : Type} (R : Bool → E → E → Prop) : Prop where
  irrefl : ∀ b e, ¬ R b e e
  symm : ∀ b e f, R b e f → R b f e
  unique : ∀ b e f g, R b e f → R b e g → f = g

#print axioms Conflicts

end Andreev.Bit
