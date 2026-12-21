import Certificates

namespace Andreev.Network

open DG285.Plane DG285.Membership.FieldInput DG29.Presentation

/-- At every admissible prime power, use the first successful modulus in the
finite presentation search, independently of the circuit. -/
theorem explicit_order {s n m k : ℕ} (hs : 2 ≤ s) (c : RawCircuit n m) (hm : m ≤ s)
    (p d : ℕ) [hp : Fact p.Prime] (hd : 0 < d)
    (h : (2 : ℝ)^128 * (s : ℝ)^2 * (Real.logb 2 s)^3 ≤ ((p^d : ℕ) : ℝ))
    (hl : johnson (p^d) ≤ k) (hu : k ≤ p^d / 3) :
    Certified (modulus p d) (monic p d) k {b // c.accepted b} := by
  let f := modulus p d
  have hf : f.Monic := monic p d
  letI : Fact (Irreducible f) := ⟨irreducible p d hd.ne'⟩
  let K := AdjoinRoot f
  letI : Fintype K := residueFintype f hf
  have hq : Q f = p^d := congrArg (fun i => p^i) (degree p d)
  have hc : Fintype.card K = p^d := (card_residue f hf).trans hq
  have hk : k < Q f := by
    have := pow_pos hp.out.pos d
    omega
  obtain ⟨w⟩ := johnson_interval hs c hm K (by rwa [hc]) (k := k)
    (by rwa [hc]) (by rwa [hc])
  exact certify_table f hf w hk

#print axioms explicit_order

end Andreev.Network
