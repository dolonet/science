import OrbitSlope
import OffNodes

namespace Andreev.Subfield

open Function Finset Andreev.Two

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}

structure Front (a : Sites q V) where
  A : Finset K
  cover : ∀ i, a.x i ∈ A
  fixed : ∀ x ∈ A, q.σ x = x
  size : A.card = r * Fintype.card V ^ 2

variable (b : OrbitBasis a)

noncomputable def OrbitBasis.B : Finset K := univ.map ⟨b.node,b.inj⟩

theorem OrbitBasis.mem (p : (V × V) × Fin r) : b.node p ∈ b.B :=
  mem_map.mpr ⟨p,mem_univ _,rfl⟩

theorem OrbitBasis.size : b.B.card = r * Fintype.card V ^ 2 := by
  rw [OrbitBasis.B,card_map,card_univ,Fintype.card_prod,Fintype.card_prod,
    Fintype.card_fin,pow_two,mul_comm]

theorem OrbitBasis.stable (z : K) (hz : z ∈ b.B) : q.σ z ∈ b.B := by
  obtain ⟨⟨j,l⟩,_,rfl⟩ := mem_map.mp hz
  change q.σ (q.σ^[l.val] (b.t j)) ∈ b.B
  rw [← q.orbit_next]
  exact b.mem (j,orbitNext q.length l)

theorem OrbitBasis.disjoint (g : Front a) {z : K} (ha : z ∈ g.A) (hb : z ∈ b.B) :
    False := by
  obtain ⟨p,_,rfl⟩ := mem_map.mp hb
  exact b.off p (g.fixed _ ha)

theorem OrbitBasis.site_out (g : Front a) (i : V) : a.x i ∉ b.B :=
  b.disjoint g (g.cover i)

theorem OrbitBasis.t_mem (j : V × V) : b.t j ∈ b.B :=
  b.mem (j,⟨0,by have := q.length; omega⟩)

theorem OrbitBasis.w_mem (j : V × V) : b.w j ∈ b.B :=
  b.last_node j ▸ b.mem (j,q.last)

theorem OrbitBasis.t_out (g : Front a) (j : V × V) : b.t j ∉ g.A :=
  fun h => b.disjoint g h (b.t_mem j)

#print axioms Front
#print axioms OrbitBasis.mem
#print axioms OrbitBasis.size
#print axioms OrbitBasis.stable
#print axioms OrbitBasis.disjoint
#print axioms OrbitBasis.site_out
#print axioms OrbitBasis.t_mem
#print axioms OrbitBasis.w_mem
#print axioms OrbitBasis.t_out

end Andreev.Subfield
