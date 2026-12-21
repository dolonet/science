import ModulusTime
import NextPrime
import OrderTime
import SmallOrders

namespace Andreev.Bit

open Andreev.Network DG285.Plane DG29.Presentation

/-- Order and presentation parameters chosen independently of the circuit. -/
structure FieldChoice where
  p : ℕ
  [hp : Fact p.Prime]
  d : ℕ
  positive : 0 < d

attribute [instance] FieldChoice.hp

def FieldChoice.q (c : FieldChoice) := c.p ^ c.d

noncomputable def FieldChoice.f (c : FieldChoice) := modulus c.p c.d

theorem FieldChoice.monic (c : FieldChoice) : c.f.Monic := DG29.Presentation.monic _ _

theorem FieldChoice.irred (c : FieldChoice) : Irreducible c.f :=
  irreducible _ _ c.positive.ne'

noncomputable def FieldChoice.word (c : FieldChoice) (k : ℕ → ℕ) :=
  wordPair (wordPair (marks c.p) (wordPair (marks c.d) (numericTable (lowerArray c.f))))
    (wordPair (marks c.q) (marks (k c.q)))

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {k : ℕ → ℕ}

theorem WordTime.fieldChoice (c : I → FieldChoice)
    (base : WordTime x (fun i => marks (c i).p))
    (degree : WordTime x (fun i => marks (c i).d))
    (order : WordTime x (fun i => marks (c i).q))
    (cap : WordTime marks (fun q => marks (k q))) :
    WordTime x (fun i => (c i).word k) := by
  have coeff := WordTime.modulusArray base degree order (fun i => (c i).positive.ne')
  exact (base.pair (degree.pair coeff)).pair (order.pair (order.trans (cap.reindex (fun i => (c i).q))))

theorem FieldChoice.certified (a : FieldChoice) {s n m : ℕ} (hs : 2 ≤ s)
    (c : RawCircuit n m) (hm : m ≤ s) (B : ℕ)
    (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q / 3)
    (hl : target B s ≤ a.q) :
    Certified a.f a.monic (k a.q) {b // c.accepted b} := by
  obtain ⟨hb,_,hlog,_⟩ := target_bounds B hs
  obtain ⟨lo,up⟩ := hk _ (hb.trans hl)
  exact explicit_order hs c hm a.p a.d a.positive (hlog.trans (Nat.cast_le.mpr hl)) lo up

#print axioms FieldChoice.monic
#print axioms FieldChoice.irred
#print axioms FieldChoice.word
#print axioms WordTime.fieldChoice
#print axioms FieldChoice.certified

end Andreev.Bit
