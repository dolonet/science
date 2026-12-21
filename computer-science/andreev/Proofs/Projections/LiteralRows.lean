import ReadableTable

namespace Andreev.Modular

open Andreev.Projection Andreev.Network
open scoped Classical

variable {K : Type} [Field K] {k n : ℕ} {A : (Fin n → Bool) → Prop}

abbrev Literal (n : ℕ) := Bool ⊕ (Fin n × Bool)

def look (z : Fin n → Bool) : Literal n → Bool
  | .inl b => b
  | .inr (i,b) => decide (z i = b)

def ExistsGraph (K : Type) [Field K] (k : ℕ) (u : K × K → Bool) : Prop :=
  ∃ f : BoundedPolynomial K k, ∀ x, u (x, f.val.eval x) = true

noncomputable def literal (t : ReadableTable K k A) (xy : K × K) : Literal n :=
  if t.matrix xy.1 xy.2 then
    if h : ∃ i, t.address i = xy.1 then
      .inr (h.choose, decide (xy.2 ∈ t.symbols h.choose true))
    else .inl true
  else .inl false

theorem symbol_decide (t : ReadableTable K k A) (i : Fin n) (y : K) (b : Bool)
    (hy : y ∈ t.symbols i b) : decide (y ∈ t.symbols i true) = b := by
  cases b
  · exact decide_eq_false (Finset.disjoint_left.mp (t.disjoint i) hy)
  · exact decide_eq_true hy

theorem literal_at (t : ReadableTable K k A) (i : Fin n) (y : K) (b : Bool)
    (hy : y ∈ t.symbols i b) : literal t (t.address i, y) = .inr (i,b) := by
  have hm := (t.partition i y).mpr (by cases b <;> simp [hy])
  have hi : ∃ j, t.address j = t.address i := ⟨i,rfl⟩
  have hc : hi.choose = i := t.address.injective hi.choose_spec
  simp only [literal, hm, if_true, dif_pos hi, hc, symbol_decide t i y b hy]

theorem literal_iff (t : ReadableTable K k A) (xy : K × K) (i : Fin n) (b : Bool) :
    literal t xy = .inr (i,b) ↔ t.address i = xy.1 ∧ xy.2 ∈ t.symbols i b := by
  rcases xy with ⟨x,y⟩
  simp only
  constructor
  · intro h
    by_cases hm : t.matrix x y = true
    · by_cases hi : ∃ j, t.address j = x
      · obtain ⟨j,rfl⟩ := hi
        rcases (t.partition j y).mp hm with hy|hy
        · rw [literal_at t j y false hy] at h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
          exact ⟨rfl,hy⟩
        · rw [literal_at t j y true hy] at h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
          exact ⟨rfl,hy⟩
      · simp [literal,hm,hi] at h
    · simp [literal,hm] at h
  · rintro ⟨rfl,hy⟩
    exact literal_at t i y b hy

#print axioms symbol_decide
#print axioms literal_at
#print axioms literal_iff

end Andreev.Modular
