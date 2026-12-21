import OddSignals
import SiteEquiv

namespace Andreev.OddPack

open Andreev.Bit

variable {F : Type} [Field F] {s d p : ℕ}

def makeView (a b : SiteRecord d) (i : Bool) : SiteView d
  | .inl (j,q,t) => if j then b q t else a q t
  | .inr (.inl _) => i
  | .inr (.inr _) => false

def checkLocal (big : 2*s < 2^d) (w : Panel d) : Place s d → F → F → Prop
  | .inl _, v, y => (∃ i : Bool, v = (i.toNat : F)) ∧ y = 0
  | .inr u, v, y => ∃ r a b : SiteRecord d, ∃ i : Bool,
      v = code r ∧ y = bundle a b i ∧
        SiteRule big u r (fun j => xor (makeView a b i j) (w u j))

theorem makeView_signal (x : Fin s → Bool) (z : Records d) (a : PackSite d) :
    makeView (z (a.next false)) (z (a.next true)) (privateInput x a) = signalPanel z x a := by
  funext j
  rcases j with ⟨b,t,i⟩|j
  · cases b <;> rfl
  · cases j <;> rfl

variable [CharP F p] [DecidableEq F]

def Layout.accepts (g : Layout F p s d) (big : 2*s < 2^d) (w : Panel d)
    (f : Place s d → F) : Prop :=
  ∀ i, checkLocal big w i (f i) (g.reads f i)

#print axioms makeView_signal

end Andreev.OddPack
