import PowerDescent

namespace Andreev.Two

/-- Trace-zero representatives of nonidentity projective involutions.
The last condition also excludes scalar matrices in characteristic two. -/
structure Reflection (F : Type) [Field F] where
  a : F
  b : F
  c : F
  det : a^2 + b*c ≠ 0
  proper : b ≠ 0 ∨ c ≠ 0 ∨ a ≠ -a

variable {F K : Type} [Field F] [Field K]

def Reflection.map (r : Reflection F) (e : F →+* K) : Reflection K where
  a := e r.a
  b := e r.b
  c := e r.c
  det := by simpa using ((map_ne_zero e).mpr r.det)
  proper := by
    rcases r.proper with h | h | h
    · exact Or.inl ((map_ne_zero e).mpr h)
    · exact Or.inr (Or.inl ((map_ne_zero e).mpr h))
    · exact Or.inr (Or.inr (by rw [← map_neg]; exact fun g => h (e.injective g)))

def Reflection.hits (r : Reflection F) (x y : F) : Prop :=
  r.a*x + r.b = (r.c*x - r.a)*y

instance Reflection.decidableHits (r : Reflection F) [DecidableEq F] (x y : F) :
    Decidable (r.hits x y) :=
  inferInstanceAs (Decidable (r.a*x + r.b = (r.c*x-r.a)*y))

theorem Reflection.symm (r : Reflection F) {x y : F} (h : r.hits x y) : r.hits y x := by
  unfold hits at h ⊢
  linear_combination h

theorem Reflection.nonpole (r : Reflection F) {x y : F} (h : r.hits x y) :
    r.c*x - r.a ≠ 0 := by
  intro eq
  apply r.det
  unfold hits at h
  rw [eq,zero_mul] at h
  linear_combination r.c * h - r.a * eq

theorem Reflection.unique (r : Reflection F) {x y z : F} (hy : r.hits x y) (hz : r.hits x z) :
    y = z :=
  mul_left_cancel₀ (r.nonpole hy) (Eq.trans (Eq.symm hy) hz)

#print axioms Reflection.map
#print axioms Reflection.symm
#print axioms Reflection.nonpole
#print axioms Reflection.unique

end Andreev.Two
