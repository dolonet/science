import Grid.ComplexityHardness
import Mathlib.Logic.Equiv.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sort

/-! The variable-ring reduction from 3-SAT to three-dimensional matching.
Only variables that occur in the input are given a ring. The three slots
are indexed separately. Identical literals in one clause give the same
token and may therefore yield the same edge. -/
namespace Grid.ThreeMatching
open Finset
open Complexity.ThreeSAT (Literal Clause Formula Sat sat satisfies)
variable {m k : ℕ}

def literal (c : Clause m) (r : Fin 3) : Literal m :=
  if r = 0 then c.1 else if r = 1 then c.2.1 else c.2.2

theorem satisfies_iff (x : Fin m → Bool) (c : Clause m) :
    satisfies x c ↔ ∃ r : Fin 3, x (literal c r).1 = (literal c r).2 := by
  constructor
  · intro h
    rcases h with h | h | h
    · exact ⟨0,by simpa [literal,sat] using h⟩
    · exact ⟨1,by simpa [literal,sat] using h⟩
    · exact ⟨2,by simpa [literal,sat] using h⟩
  · rintro ⟨r,h⟩
    fin_cases r <;> simp only [literal,Fin.reduceEq,if_true,if_false] at h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

def used (F : Formula m k) : Finset (Fin m) :=
  univ.image (fun p : Fin k × Fin 3 => (literal (F p.1) p.2).1)

def variableAt (F : Formula m k) (j : Fin k) (r : Fin 3) : ↥(used F) :=
  ⟨(literal (F j) r).1,mem_image.mpr ⟨(j,r),mem_univ _,rfl⟩⟩

abbrev Port (F : Formula m k) := ↥(used F) × Fin (k+1)

def portCount (F : Formula m k) : ℕ := (used F).card*(k+1)

theorem port_card (F : Formula m k) : Fintype.card (Port F) = portCount F := by
  simp [portCount]

theorem clause_le_portCount (F : Formula m k) : k ≤ portCount F := by
  cases k with
  | zero => omega
  | succ k =>
    have hu : 0 < (used F).card := card_pos.mpr ⟨_,(variableAt F 0 0).property⟩
    unfold portCount
    exact (Nat.le_succ (k+1)).trans (Nat.le_mul_of_pos_left _ hu)

abbrev Side (F : Formula m k) := Port F ⊕ Fin k ⊕ Fin (portCount F-k)
abbrev Token (F : Formula m k) := Port F × Bool

def width (F : Formula m k) := 2*portCount F

theorem side_card (F : Formula m k) : Fintype.card (Side F) = width F := by
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,port_card,width]
  have := clause_le_portCount F
  omega

theorem token_card (F : Formula m k) : Fintype.card (Token F) = width F := by
  rw [Fintype.card_prod,port_card,Fintype.card_bool,width,mul_comm]

theorem width_bound (F : Formula m k) : width F ≤ 6*k*(k+1) := by
  have hc : (used F).card ≤ 3*k := by
    have := card_image_le (s:=univ) (f:=fun p : Fin k × Fin 3 => (literal (F p.1) p.2).1)
    simpa [used,Fintype.card_prod,Nat.mul_comm] using this
  unfold width portCount
  calc
    _ ≤ 2*((3*k)*(k+1)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hc)
    _ = _ := by ring

def ringStep (value : Bool) (j : Fin (k+1)) : Fin (k+1) :=
  if value then finRotate (k+1) j else j

def clauseToken (F : Formula m k) (j : Fin k) (r : Fin 3) : Token F :=
  ((variableAt F j r,j.castSucc),(literal (F j) r).2)

/-- The three kinds of edges are ring, clause and padding edges. -/
def Allowed (F : Formula m k) (a b : Side F) (c : Token F) : Prop :=
  match a with
  | .inl p => ∃ value : Bool, b = .inl (p.1,ringStep value p.2) ∧ c = (p,!value)
  | .inr (.inl j) => b = .inr (.inl j) ∧ ∃ r : Fin 3, c = clauseToken F j r
  | .inr (.inr j) => b = .inr (.inr j)

instance allowedDecidable (F : Formula m k) (a b : Side F) (c : Token F) :
    Decidable (Allowed F a b c) := by
  cases a with
  | inl p =>
    change Decidable (∃ value : Bool, b = Sum.inl (p.1,ringStep value p.2) ∧ c = (p,!value))
    infer_instance
  | inr s =>
    cases s with
    | inl j =>
      change Decidable (b = Sum.inr (Sum.inl j) ∧ ∃ r : Fin 3, c = clauseToken F j r)
      infer_instance
    | inr j =>
      change Decidable (b = Sum.inr (Sum.inr j))
      infer_instance

def edges (F : Formula m k) : Finset (Side F × Side F × Token F) :=
  univ.filter (fun p => Allowed F p.1 p.2.1 p.2.2)

theorem edges_bound (F : Formula m k) : (edges F).card ≤ (6*k*(k+1))^3 := by
  have h := card_filter_le (s:=univ) (fun p : Side F × Side F × Token F => Allowed F p.1 p.2.1 p.2.2)
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,side_card,token_card] at h
  exact h.trans ((show width F*(width F*width F) = (width F)^3 by ring).le.trans
    (Nat.pow_le_pow_left (width_bound F) 3))

/-- The first coordinate indexes the matching. The other coordinates are
bijections because the three parts have equal cardinality. -/
def Perfect (F : Formula m k) : Prop :=
  ∃ (b : Side F → Side F) (c : Side F → Token F),
    Function.Injective b ∧ Function.Injective c ∧ ∀ a, Allowed F a (b a) (c a)

def portEquiv (F : Formula m k) : Port F ≃ Fin (portCount F) :=
  let index : ↥(used F) ≃ Fin (used F).card := (orderIsoOfFin (used F) rfl).toEquiv.symm
  (Equiv.prodCongr index (Equiv.refl _)).trans finProdFinEquiv

def sideEquiv (F : Formula m k) : Side F ≃ Fin (width F) :=
  (Equiv.sumCongr (portEquiv F) finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by
      unfold width
      have := clause_le_portCount F
      omega)))

def tokenEquiv (F : Formula m k) : Token F ≃ Fin (width F) :=
  (Equiv.prodCongr (portEquiv F) finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (mul_comm _ _)))

end Grid.ThreeMatching
