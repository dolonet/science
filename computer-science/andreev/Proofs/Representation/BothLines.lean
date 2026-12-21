import Plane

namespace DG285.Plane.Tower

open Polynomial

variable {F K : Type} [Field F] [Fintype F] [Field K]
variable (t : Tower F K) {s : ℕ}

private theorem affine_natDegree_le (a b : K) :
    (C a + C b * X : K[X]).natDegree ≤ 1 := by
  have hC : (C a).natDegree ≤ 1 := by simp
  have hX : (C b * X : K[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans (by simp)
  simpa only [max_self] using natDegree_add_le_of_le hC hX

-- The ambient tests apply to the entire embedded plane. A line uses
-- parameters in the embedded base field, which Frobenius fixes.
private theorem affine_line_constant
    (inj : Function.Injective (fun w : F × F => t.pt w.1 w.2))
    (hs : 0 < s) (hsp : s ≤ Fintype.card F)
    (big : 8 * (s - 1) < Fintype.card F)
    (p : K[X]) (f : F → F → F)
    (hp : p.natDegree ≤ Fintype.card F * (s - 1))
    (h : ∀ a b, p.eval (t.pt a b) = t.emb (f a b))
    (coords : F → F × F) (a b : K)
    (hcoords : ∀ z, a + b * t.emb z = t.pt (coords z).1 (coords z).2)
    (V : Finset F) (hc : V.card ≤ 4)
    (hv : ∀ z, f (coords z).1 (coords z).2 ∈ V) :
    ∀ z, f (coords z).1 (coords z).2 = f (coords 0).1 (coords 0).2 := by
  let addr : F × F ↪ K := ⟨fun w => t.pt w.1 w.2, inj⟩
  let emb : F ↪ K := ⟨t.emb, t.emb.injective⟩
  let ambient := Finset.univ.map addr
  let parameters := Finset.univ.map emb
  let l : K[X] := C a + C b * X
  let l' : K[X] := C (t.σ a) + C (t.σ b) * X
  have hinvol : ∀ y ∈ ambient, t.σ (t.σ y) = y := by
    intro y hy
    obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_map.mp hy
    change t.σ (t.σ (t.pt u v)) = t.pt u v
    simp only [pt, map_add, map_mul, t.fix, t.square]
  have hfixed : ∀ y ∈ ambient, t.σ (p.eval y) = p.eval y := by
    intro y hy
    obtain ⟨⟨u, v⟩, _, rfl⟩ := Finset.mem_map.mp hy
    change t.σ (p.eval (t.pt u v)) = p.eval (t.pt u v)
    rw [h, t.fix]
  have hambient : Fintype.card F * Fintype.card F ≤ ambient.card := by
    simp [ambient, Fintype.card_prod]
  have hparamCard : 4 * (2 * (s - 1)) < parameters.card := by
    simpa only [parameters, Finset.card_map, Finset.card_univ, ← Nat.mul_assoc] using big
  have hfrob : ∀ y ∈ parameters, l.eval y ^ Fintype.card F = l'.eval y := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
    change l.eval (t.emb z) ^ Fintype.card F = l'.eval (t.emb z)
    simp only [← t.pow, l, l', eval_add, eval_mul, eval_C, eval_X, map_add, map_mul, t.fix]
  have heval (z : F) :
      p.eval (l.eval (t.emb z)) = t.emb (f (coords z).1 (coords z).2) := by
    simpa only [l, eval_add, eval_mul, eval_C, eval_X, hcoords] using
      h (coords z).1 (coords z).2
  have hvalues : ∀ y ∈ parameters, p.eval (l.eval y) ∈ V.map emb := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
    change p.eval (l.eval (t.emb z)) ∈ V.map emb
    rw [heval]
    exact Finset.mem_map.mpr ⟨_, hv z, rfl⟩
  obtain ⟨v, _, hconst⟩ := Lines.constant_on_line p l l' t.σ
    ambient parameters (V.map emb) hs hsp hp t.pow hinvol hfixed hambient
    (affine_natDegree_le _ _) (affine_natDegree_le _ _) hfrob hvalues
    (by simpa only [Finset.card_map] using hc) hparamCard
  have hvalue (z : F) : t.emb (f (coords z).1 (coords z).2) = v := by
    rw [← heval]
    exact hconst (t.emb z) (Finset.mem_map.mpr ⟨z, Finset.mem_univ _, rfl⟩)
  intro z
  exact t.emb.injective ((hvalue z).trans (hvalue 0).symm)

/-- In D.1, the line with first coordinate x has constant output. -/
theorem row_constant
    (inj : Function.Injective (fun w : F × F => t.pt w.1 w.2))
    (hs : 0 < s) (hsp : s ≤ Fintype.card F)
    (big : 8 * (s - 1) < Fintype.card F)
    (p : K[X]) (f : F → F → F)
    (hp : p.natDegree ≤ Fintype.card F * (s - 1))
    (h : ∀ a b, p.eval (t.pt a b) = t.emb (f a b))
    (x : F) (V : Finset F) (hc : V.card ≤ 4) (hv : ∀ b, f x b ∈ V) :
    ∀ b, f x b = f x 0 :=
  t.affine_line_constant inj hs hsp big p f hp h (fun z => (x, z))
    (t.emb x) t.ω (fun _ => rfl) V hc hv

/-- In D.1, the line with second coordinate x has constant output. -/
theorem col_constant
    (inj : Function.Injective (fun w : F × F => t.pt w.1 w.2))
    (hs : 0 < s) (hsp : s ≤ Fintype.card F)
    (big : 8 * (s - 1) < Fintype.card F)
    (p : K[X]) (f : F → F → F)
    (hp : p.natDegree ≤ Fintype.card F * (s - 1))
    (h : ∀ a b, p.eval (t.pt a b) = t.emb (f a b))
    (x : F) (V : Finset F) (hc : V.card ≤ 4) (hv : ∀ a, f a x ∈ V) :
    ∀ a, f a x = f 0 x :=
  t.affine_line_constant inj hs hsp big p f hp h (fun z => (z, x))
    (t.ω * t.emb x) 1 (fun z => by simp [pt, add_comm]) V hc hv

#print axioms row_constant
#print axioms col_constant

end DG285.Plane.Tower
