import FiniteChart
import RationalRows
import ChoosePairs

namespace Andreev.Two

open Finset

def lengthBound (g n : ℕ) := (4*g+2)*n

abbrev Batch (X : Type) [Fintype X] := Fin (2*Fintype.card X)
abbrev Back (X J : Type) [Fintype X] := Batch X ⊕ (J × Batch X) × Bool

variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq K]

theorem back_size (X J : Type) [Fintype X] [Fintype J] :
    Fintype.card (Back X J) = lengthBound (Fintype.card J) (Fintype.card X) := by
  simp only [Back,Batch,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    lengthBound]
  ring

structure Geometry (q : SquareField F K) (x : X ↪ Option F) (r : J → Reflection F) where
  chart : SiteChart x r
  A : Finset F
  v : Batch X ↪ F
  t : J × Batch X → K
  size : A.card = lengthBound (Fintype.card J) (Fintype.card X)
  sites : ∀ i, chart.site i ∈ A
  outside : ∀ i, v i ∉ A
  chosen : ∀ p : J × Batch X, t p ∈ q.pool (chart.flip p.1)
  distinct : Function.Injective (fun p : (J × Batch X) × Bool =>
    if p.2 then q.σ (t p.1) else t p.1)

theorem geometry (q : SquareField F K) (x : X ↪ Option F) (r : J → Reflection F)
    (room : 4 * lengthBound (Fintype.card J) (Fintype.card X) ≤ Fintype.card F) :
    Nonempty (Geometry q x r) := by
  classical
  unfold lengthBound at room
  rw [Nat.add_mul, Nat.mul_assoc] at room
  have two : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have gzero := Nat.zero_le (Fintype.card J * Fintype.card X)
  have avoid : (Fintype.card J + 1) * Fintype.card X ≤ Fintype.card F := by
    rw [Nat.add_mul,one_mul]
    omega
  obtain ⟨o,site,images⟩ := avoid_images x (fun j => (r j).act) avoid
  obtain ⟨c⟩ := siteChart_of_pole x r o site images
  have small : 2 * Fintype.card X ≤ lengthBound (Fintype.card J) (Fintype.card X) :=
    Nat.mul_le_mul_right _ (by omega)
  obtain ⟨A,v,hA,hx,hv⟩ := rational_rows c.site small (by
    unfold lengthBound; rw [Nat.add_mul,Nat.mul_assoc]; exact room)
  have bound : 2 * Fintype.card (J × Batch X) + 2 ≤ Fintype.card F := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.mul_left_comm (Fintype.card J)]
    omega
  obtain ⟨t,ht,hinj⟩ := q.choose_pairs (fun p : J × Batch X => c.flip p.1) bound
  exact ⟨c,A,v,t,hA,hx,hv,ht,hinj⟩

#print axioms back_size
#print axioms Geometry
#print axioms geometry

end Andreev.Two
