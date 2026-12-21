import FixedSize
import GridExec

/-! Composition for the fourth-power specialization of the two corollaries.
The input to fixed_family contains no fields, encodings, or circuit-specific
advice. It proves mathematical existence, including the size bound. The
evaluation algorithm in GridExec takes an ordered field presentation. -/
namespace DG29
open DG285 DG285.Grid DG285.Plane Andreev.Projection
open scoped Classical BigOperators
noncomputable section
attribute [local instance] boundedPolynomialFintype

def ordered (K : Type) [Fintype K] : Enumeration K :=
  ⟨Finset.univ.toList, Finset.univ.nodup_toList, fun x => Finset.mem_toList.mpr (Finset.mem_univ x)⟩

/-- All conclusions use the same matrix. The representation includes
the inverse maps and the readout law, not just equality of cardinalities. -/
def Exact (K : Type) [Field K] [Fintype K] {n s : ℕ} (c : Circuit n s) (k : ℕ) : Prop :=
  ∃ (M : K → K → Bool) (R : Result K c k),
    (∀ x y, M x y = true ↔ R.rep.marked x y) ∧
    ((∃ f : BoundedPolynomial K k, ∀ x, M x (f.val.eval x) = true) ↔ ∃ x, accepted c x) ∧
    Fintype.card {f : BoundedPolynomial K k // ∀ x, M x (f.val.eval x) = true} =
      Fintype.card {x // accepted c x} ∧
    ∀ (A B : Type) [CommSemiring A] [CommSemiring B] (φ : A →+* B),
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ)
        (fun cell => R.rep.cellWeight (fun i b => MvPolynomial.X (i,b)) cell.1 cell.2)
        (nisanWigderson K A k) =
        ∑ x : {x // accepted c x}, ∏ i,
          (MvPolynomial.X (i,x.val i) : MvPolynomial (Fin n × Bool) B)

theorem exact_at_room {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    {s n k : ℕ} (t : Tower F K) (c : Circuit n s) (h : Room F K s k) :
    Exact K c k := by
  let z := schemeFromEnumeration (ordered F) c h.1
  let e := ordered K
  refine ⟨gridCell t z c e k, gridResult t z c e h, gridCell_correct t z c e h,
    grid_exists_iff t z c e h, grid_solution_count t z c e h, ?_⟩
  intro A B _ _ φ
  have hh := grid_projection t z c e h φ
  simp only [gridWeight_correct t z c e h] at hh
  exact hh

def cost (p a : ℕ) := p^4 * 1048576 * a^4 * (Nat.clog 2 a + 1)^2

theorem cost_poly (p a : ℕ) : cost p a ≤ p^4 * 1048576 * (a+1)^6 := by
  have hc : Nat.clog 2 a ≤ a :=
    (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (le_two_pow_self a)
  unfold cost
  rw [mul_assoc (p^4*1048576), show (a+1)^6 = (a+1)^4 * (a+1)^2 by ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_left (by omega) _))

theorem third (q : ℕ) (hq : 2 ≤ q) : 3 * johnson q ≤ q := by
  have h := small hq (maximal hq).1
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (johnson q)
  omega

variable (p : ℕ) [hp : Fact p.Prime]

/-- One polynomially bounded extension size works at once for every circuit
of the given size and every degree in the range. The lower size a can
include any threshold in an eventually valid degree convention. -/
theorem fixed_family {s a : ℕ} (hs : 2 ≤ s) (ha : (p+1)*s ≤ a) :
    ∃ m : ℕ, m ≠ 0 ∧
      let K := GaloisField p (m*4)
      let q := Fintype.card K
      a ≤ q ∧ q ≤ cost p a ∧
      IsGreatest {d : ℕ | (d : ℝ) < (1/2 : ℝ) * Real.sqrt (q / Real.logb 2 q)}
        (johnson q) ∧
      ∀ n (c : Circuit n s) k, johnson q ≤ k → 3*k ≤ q → Exact K c k := by
  obtain ⟨m,b,hm,hl,large,hu,margin,hq⟩ := fixed_size hp.out hs ha
  let K := GaloisField p (m*4)
  have he : Fintype.card K = (p^m)^4 := by
    rw [GaloisField.card p (m*4) (by omega), pow_mul]
  let g := gridParams p m he hm hu large margin
  have hl' : a ≤ Fintype.card K := he.symm ▸
    hl.trans (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  refine ⟨m,hm,hl',he.le.trans hq,strict_johnson Fintype.one_lt_card,?_⟩
  intro n c k hk hu'
  exact exact_at_room g.tower c (room_through_third g hk hu')

theorem fixed_at_johnson {s : ℕ} (hs : 2 ≤ s) :
    ∃ m : ℕ, m ≠ 0 ∧
      let K := GaloisField p (m*4)
      let q := Fintype.card K
      q ≤ p^4 * 1048576 * ((p+1)*s+1)^6 ∧
      ∀ n (c : Circuit n s), Exact K c (johnson q) := by
  obtain ⟨m,hm,_,hq,_,h⟩ := fixed_family p hs (le_refl _)
  exact ⟨m,hm,hq.trans (cost_poly _ _),fun n c => h n c _ le_rfl (third _ Fintype.one_lt_card)⟩

#print axioms exact_at_room
#print axioms cost_poly
#print axioms fixed_family
#print axioms fixed_at_johnson
end
end DG29
