import LiteralRead
import ModularNode
import MajorityCircuit
import PointField

namespace Andreev.Modular

open Andreev.Projection Andreev.Network Andreev.Bit

variable {p n : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I]

theorem literal_degree (v : Fin n → I) (l : Literal n) :
    Deg I (ZMod p) 1 (fun x => flag p (look (fun j => decide (v j ∈ x)) l)) := by
  rcases l with b|⟨j,a⟩
  · exact Deg.fixed (flag p b)
  · have h : Deg I (ZMod p) 1 (fun x => flag p (decide (v j ∈ x))) :=
      (Deg.var (v j)).congr (by intro x; simp [flag,bit])
    apply (polar_degree a h).congr
    intro x
    exact polar_flag a _

/-- Each cell is constant or a signed variable on the original Boolean cube. -/
theorem majority_table (K : Type) [Field K] [Fintype K] {k m : ℕ}
    (below : k < Fintype.card K)
    (room : (48504000000 : ℝ) * ((32*(2*m+1)^2 : ℕ) : ℝ) ≤ pointBound (Fintype.card K) k) :
    ∃ b : K × K → Finset (Fin (2*m+1)) → Bool,
      (∀ j, Deg _ (ZMod p) 1 (fun x => flag p (b j x))) ∧
      ∀ x, ExistsGraph K k (fun j => b j x) ↔ m < x.card := by
  obtain ⟨s,c,hs,hc⟩ := majority_circuit m
  have two : 2 ≤ 32*(2*m+1)^2 := by
    have h : 0 < (2*m+1)^2 := by positivity
    omega
  obtain ⟨t⟩ := point_field two c (hs.trans (by omega)) K below room
  let v : Fin ((2*m+1)*(2*m+1)) → Fin (2*m+1) :=
    fun j => (finProdFinEquiv.symm j).1
  refine ⟨fun j x => look (fun i => decide (v i ∈ x)) (literal t j),
    fun j => literal_degree v (literal t j), fun x => ?_⟩
  exact (literal_exists t (fun i => decide (v i ∈ x))).trans (hc x)

#print axioms literal_degree
#print axioms majority_table

end Andreev.Modular
