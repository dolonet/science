import TraceSorting

namespace Andreev.Direct

open scoped Classical

variable {d M : ℕ}

noncomputable def cityWord (path : Fin M ↪ Position d) (v : Fin M → Fin M)
    (i : Position d) : Fin (M+1) :=
  if h : ∃ j, path j = i then (v h.choose).succ else 0

def asNat (x : Position d → Fin (M+1)) (i : ℕ) :=
  if h : i < 2^d then (x ⟨i,h⟩).val else 0

def cityTarget (d M i : ℕ) := i+1-(2^d-M)

theorem city_at (path : Fin M ↪ Position d) (v : Fin M → Fin M) (j : Fin M) :
    cityWord path v (path j) = (v j).succ := by
  have h : ∃ k, path k = path j := ⟨j,rfl⟩
  rw [cityWord,dif_pos h,path.injective h.choose_spec]

theorem city_off (path : Fin M ↪ Position d) (v : Fin M → Fin M) (i : Position d)
    (h : ¬∃ j, path j = i) : cityWord path v i = 0 := dif_neg h

theorem as_nat_at (x : Position d → Fin (M+1)) (i : Position d) :
    asNat x i.val = (x i).val := dif_pos i.isLt

theorem city_sorted (d M : ℕ) : InOrder (2^d) false (cityTarget d M) := by
  intro i j h _
  exact Nat.sub_le_sub_right (Nat.succ_le_succ h) _

#print axioms city_at
#print axioms city_off
#print axioms as_nat_at
#print axioms city_sorted

end Andreev.Direct
