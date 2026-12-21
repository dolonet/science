import BitonicWords

namespace Andreev.Direct

def SameBag (n : ℕ) (x y : ℕ → ℕ) : Prop :=
  ∀ f : ℕ → ℕ, (∑ i ∈ Finset.range n, f (x i)) = ∑ i ∈ Finset.range n, f (y i)

def back (n : ℕ) (x : ℕ → ℕ) (i : ℕ) := x (i+n)

def earlier (desc : Bool) (n : ℕ) (x : ℕ → ℕ) :=
  if desc then highs n x else lows n x

def later (desc : Bool) (n : ℕ) (x : ℕ → ℕ) :=
  if desc then lows n x else highs n x

theorem SameBag.trans {n : ℕ} {x y z : ℕ → ℕ} (a : SameBag n x y) (b : SameBag n y z) :
    SameBag n x z := fun f => (a f).trans (b f)

theorem SameBag.symm {n : ℕ} {x y : ℕ → ℕ} (a : SameBag n x y) :
    SameBag n y x := fun f => (a f).symm

theorem sameBag_of_agree {n : ℕ} {x y : ℕ → ℕ} (h : ∀ i, i < n → x i = y i) :
    SameBag n x y := by
  intro f
  exact Finset.sum_congr rfl fun i hi => congrArg f (h i (Finset.mem_range.mp hi))

#print axioms SameBag.trans
#print axioms SameBag.symm
#print axioms sameBag_of_agree

end Andreev.Direct
