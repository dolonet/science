import FixedFamily
import HCVerifierGrid
import VNPIndices

namespace DG29.NW
open DG285 DG285.Grid DG285.Plane DG285.HCProjection Andreev.Projection
open scoped Classical
noncomputable section

variable {K V R : Type} [Field K] [Fintype K] [Fintype V] [DecidableEq V]
  [Field R] {k n s : ℕ}

def IsProjection {A B : Type} (f : MvPolynomial A R) (g : MvPolynomial B R) : Prop :=
  ∃ σ : A → MvPolynomial B R,
    (∀ i, (∃ a : R, σ i = MvPolynomial.C a) ∨ ∃ j, σ i = MvPolynomial.X j) ∧
    MvPolynomial.eval₂Hom MvPolynomial.C σ f = g

def PProjection {A B : ℕ → Type}
    (f : ∀ i, MvPolynomial (A i) R) (g : ∀ i, MvPolynomial (B i) R) : Prop :=
  ∃ C d : ℕ, ∀ i, ∃ j, j ≤ C*(i+1)^d ∧ IsProjection (f j) (g i)

private def arcRep (c : Circuit n s) (r : Result K c k) (e : Arc V ≃ Fin n) :
    Representation K K (BoundedPolynomial K k) (Arc V) Bool where
  toTable := r.rep.toTable
  address := e.toEmbedding.trans r.rep.address
  read := r.rep.read ∘ e
  accepts x := accepted c (x ∘ e.symm)
  equiv := r.rep.equiv.trans (Equiv.subtypeEquiv (Equiv.arrowCongr e.symm (Equiv.refl Bool))
    (by
      intro x
      change r.rep.accepts x ↔ accepted c ((x ∘ e) ∘ e.symm)
      rw [r.onBits]
      simp only [Function.comp_def,Equiv.apply_symm_apply]))
  read_eq p i := r.rep.read_eq p (e i)

theorem projection_of_exact (c : Circuit n s) (root : V) (e : Arc V ≃ Fin n)
    (hc : ∀ bits, accepted c (bits ∘ e.symm) ↔ Hamiltonian root (fromIncidence bits))
    (hr : Exact K c k) :
    IsProjection (nisanWigderson K R k) (hamiltonianPolynomial root R) := by
  obtain ⟨_,r,_⟩ := hr
  let a := arcRep c r e
  refine ⟨_,?_,nisanWigderson_projection_hamiltonian root a r.onPoly hc⟩
  rintro ⟨x,y⟩
  dsimp only
  by_cases hm : a.marked x y
  · by_cases hi : ∃ i, a.address i = x
    · obtain ⟨i,rfl⟩ := hi
      rw [a.cellWeight_marked_address _ i hm]
      unfold arcWeight
      split
      · exact Or.inr ⟨i,rfl⟩
      · exact Or.inl ⟨1,by simp⟩
    · rw [a.cellWeight_marked_other _ hm hi]
      exact Or.inl ⟨1,by simp⟩
  · rw [a.cellWeight_unmarked _ hm]
    exact Or.inl ⟨0,by simp⟩

abbrev Vert (i : ℕ) := Fin (i+2)
def HC (R : Type) [Field R] (i : ℕ) : MvPolynomial (Arc (Vert i)) R :=
  hamiltonianPolynomial (0 : Vert i) R

theorem verifier_size (i : ℕ) :
    ∃ (s : ℕ) (c : Circuit ((i+2)*(i+2)) s),
      s ≤ 512*(i+1)^3 ∧ ∀ bits : Arc (Vert i) → Bool,
        accepted c (bits ∘ finProdFinEquiv.symm) ↔
          Hamiltonian (0 : Vert i) (fromIncidence bits) := by
  obtain ⟨s,c,h,e⟩ := HCVerifier.hamiltonian_grid_verifier (0 : Vert i)
  refine ⟨s,c,h.trans ?_,e⟩
  ring_nf
  omega

variable (p : ℕ) [hp : Fact p.Prime]

def ExtNW (R : Type) [Field R] (k : ℕ → ℕ) (j : ℕ) :=
  nisanWigderson (extIndex p j) R (k (Fintype.card (extIndex p j)))

theorem extIndex_at_power {q d : ℕ} (e : q = p^d) (big : 3 ≤ q) :
    Fintype.card (extIndex p (q-3)) = q := by
  rw [extIndex_card, Nat.sub_add_cancel big, e, Nat.clog_pow p d hp.out.one_lt]

/-- Does not take any verifier, representation or projection as input. -/
theorem fixed_HC (R : Type) [Field R] (k : ℕ → ℕ) (N : ℕ)
    (degree : ∀ q ≥ N, johnson q ≤ k q ∧ 3*k q ≤ q) :
    PProjection (ExtNW p R k) (HC R) := by
  let B := (p+1)*512+N+4
  refine ⟨p^4*1048576*B^6,18,?_⟩
  intro i
  obtain ⟨s,c,hs,hc⟩ := verifier_size i
  let a := (p+1)*s+N+3
  have ha : (p+1)*s ≤ a := by dsimp [a]; omega
  obtain ⟨m,b,hm,hl,large,hu,margin,hq⟩ := fixed_size hp.out (size_ge_two c) ha
  let q := (p^m)^4
  have haq : a ≤ q := hl.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hn : N ≤ q := ((Nat.le_add_left N ((p+1)*s)).trans (Nat.le_add_right _ 3)).trans haq
  have h3 : 3 ≤ q := (Nat.le_add_left 3 _).trans haq
  have he := extIndex_at_power p (show q = p^(m*4) by rw [pow_mul]) h3
  let par := gridParams p m he hm hu large margin
  refine ⟨q-3,?_,?_⟩
  · have hA : a+1 ≤ B*(i+1)^3 := by
      have h1 := Nat.mul_le_mul_left (p+1) hs
      have h2 := Nat.mul_le_mul_left (N+4) (show 1 ≤ (i+1)^3 from Nat.one_le_pow _ _ (by omega))
      dsimp [a,B]
      ring_nf at h1 h2 ⊢
      omega
    calc
      _ ≤ q := Nat.sub_le _ _
      _ ≤ cost p a := hq
      _ ≤ p^4*1048576*(a+1)^6 := cost_poly _ _
      _ ≤ p^4*1048576*(B*(i+1)^3)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA _)
      _ = _ := by rw [mul_pow,← pow_mul,← mul_assoc]
  · have hk := degree (Fintype.card (extIndex p (q-3))) (he.symm ▸ hn)
    exact projection_of_exact c (0 : Vert i) finProdFinEquiv hc
      (exact_at_room par.tower c (room_through_third par hk.1 hk.2))

#print axioms projection_of_exact
#print axioms verifier_size
#print axioms fixed_HC
end
end DG29.NW
