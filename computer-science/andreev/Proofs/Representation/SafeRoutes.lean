import Avoid
import Contacts
import OrbitSets
import RouteTable

namespace Andreev.Routing

open Finset Andreev.Word Andreev.CubicFiber
open scoped Classical

private theorem mass_lt {n B q : ℕ} (hB : 1 ≤ B) (hq : (256 * (n + 1) * B)^2 ≤ q) :
    n * (10 * (64 * (q * (32*B)))) * q^2 +
      n^2 * (q^2 * (2*B * 6 * (64 * (q * (32*B))))) < q^4 := by
  let z := (n + 1) * B
  have hz : 1 ≤ z := Nat.one_le_iff_ne_zero.mpr (by dsimp [z]; positivity)
  have hn : n * B ≤ z := Nat.mul_le_mul_right _ (by omega)
  have hsq := Nat.pow_le_pow_left hn 2
  have hz2 := Nat.le_self_pow (by decide : 2 ≠ 0) z
  have hq' : 65536 * z^2 ≤ q := by
    calc
      _ = (256 * (n + 1) * B)^2 := by dsimp [z]; ring
      _ ≤ q := hq
  have h : 20480 * (n*B) + 24576 * (n*B)^2 < q := by omega
  calc
    _ = (20480 * (n*B) + 24576 * (n*B)^2) * q^3 := by ring
    _ < q * q^3 := Nat.mul_lt_mul_of_pos_right h (pow_pos (by omega) _)
    _ = q^4 := by ring

def Good {K : Type} [Field K] (c : K) (x : Option K) : Prop :=
  ∃ z : K, x = some z ∧ z ≠ 0 ∧ z ≠ 1 ∧ z ≠ c ∧ tau 1 z ≠ z ∧ tau c z ≠ z

/-- Find a cubic seed that avoids all bad locations and all contacts between
segments with disjoint endpoints, for a given sampling map. -/
theorem safe_seed {K N : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype N]
    (a b : N → K) (hab : ∀ i, a i ≠ b i) {c : K} {S r} {B : ℕ}
    (ht : Table c S r B) (hc : c ≠ 0) (hB : 1 ≤ B)
    (hq : (256 * (Fintype.card N + 1) * B)^2 ≤ Fintype.card K)
    (σ : K → Option K) (hσ : ∀ a, σ a ∈ S)
    (count : ∀ (P : Option K × Option K → Prop) [DecidablePred P],
      (univ.filter fun p : K × K => P (σ p.1, σ p.2)).card ≤
        64 * ((S ×ˢ S).filter P).card) :
    ∃ s : Seed K,
      (∀ i, ∀ x ∈ r (σ (label s (a i))) (σ (label s (b i))), Good c x) ∧
      ∀ i j, Separate a b i j →
        Disjoint (r (σ (label s (a j))) (σ (label s (b j))))
          ((r (σ (label s (a i))) (σ (label s (b i)))).biUnion (touch c)) := by
  let R (p : K × K) := r (σ p.1) (σ p.2)
  let M := 64 * (Fintype.card K * (32*B))
  have load (z : Option K) : (univ.filter fun p => z ∈ R p).card ≤ M :=
    (count (fun p => z ∈ r p.1 p.2)).trans (Nat.mul_le_mul_left _ (ht.2.2 z))
  have size (p : K × K) : (R p).card ≤ 2*B :=
    (ht.2.1 _ (hσ p.1) _ (hσ p.2)).2.2.2
  obtain ⟨F, hF, good⟩ := good_locations hc
  have bad := (forbidden_bound R F load).trans (Nat.mul_le_mul_right M hF)
  have both := contacts_bound R (touch c) load size (touch_card c)
  have bound := Nat.add_le_add
    (Nat.mul_le_mul_right (Fintype.card K ^ 2) (Nat.mul_le_mul_left (Fintype.card N) bad))
    (Nat.mul_le_mul_left (Fintype.card N ^ 2) both)
  obtain ⟨s, hs, sep⟩ := avoid R F (touch c) a b hab (bound.trans_lt (mass_lt hB hq))
  refine ⟨s, ?_, sep⟩
  intro i x hx
  exact good x (fun h => Finset.disjoint_left.mp (hs i) hx h)

/-- One assignment of addresses for all segment ends. Disjoint-endpoint
segments have no common orbit on either side. -/
theorem safe_routes {K N : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype N]
    (a b : N → K) (hab : ∀ i, a i ≠ b i) {c : K} {S r} {B : ℕ}
    (ht : Table c S r B) (hc : c ≠ 0) (hB : 1 ≤ B)
    (hq : (256 * (Fintype.card N + 1) * B)^2 ≤ Fintype.card K) :
    ∃ (g : K → Option K) (P : N → Finset (Option K)),
      (∀ i, g (a i) ∈ P i ∧ g (b i) ∈ P i ∧ Joined c (P i) ∧ (P i).card ≤ 2*B) ∧
      (∀ i, ∀ x ∈ P i, Good c x) ∧
      ∀ i j, Separate a b i j → Disjoint (P j) ((P i).biUnion (touch c)) := by
  obtain ⟨σ, hσ, count⟩ := sample (K := K) S ht.1
  obtain ⟨s, good, sep⟩ := safe_seed a b hab ht hc hB hq σ hσ count
  refine ⟨σ ∘ label s, fun i => r (σ (label s (a i))) (σ (label s (b i))), ?_, good, sep⟩
  intro i
  exact ht.2.1 _ (hσ _) _ (hσ _)

#print axioms safe_seed
#print axioms safe_routes

end Andreev.Routing
