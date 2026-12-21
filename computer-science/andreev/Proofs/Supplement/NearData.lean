import NearBinary
import NearSum

namespace Andreev.NearTable

variable {K : Type} [Field K] {n : ℕ}

structure Layout (K : Type) [Field K] (n : ℕ) where
  addr : Fin n ↪ K
  extra : K
  apart : ∀ i, addr i ≠ extra
  v : Fin n → K
  nz : ∀ i, v i ≠ 0
  inj : Function.Injective (fun x : Fin n → Bool => ∑ i, if x i then v i else 0)

theorem layout (K : Type) [Field K] [Fintype K] [CharP K 2]
    (card : Fintype.card K = 2^n) : Nonempty (Layout K n) := by
  obtain ⟨v,nz,inj⟩ := binary_basis K card
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (n+1)) ≤ Fintype.card K by
      rw [Fintype.card_fin,card]
      exact Nat.lt_two_pow n)
  refine ⟨⟨Fin.castSuccEmb.trans a,a (Fin.last n),?_,v,nz,inj⟩⟩
  intro i h
  have he : i.val = n := congrArg Fin.val (a.injective h)
  exact i.isLt.ne he

namespace Layout

variable (l : Layout K n)

def symbol (i : Fin n) (b : Bool) : K := if b then l.v i else 0

def code (x : Fin n → Bool) : K := ∑ i, l.symbol i (x i)

theorem code_injective : Function.Injective l.code := l.inj

theorem symbol_injective (i : Fin n) : Function.Injective (l.symbol i) := by
  intro b c h
  cases b <;> cases c <;> simp_all [symbol,l.nz,(l.nz _).symm]

def Allowed (p : (Fin n → Bool) → Prop) (z y : K) : Prop :=
  (∀ i, l.addr i = z → y = 0 ∨ y = l.v i) ∧
  (z = l.extra → ∃ x, p x ∧ y = l.code x) ∧
  (z ≠ l.extra → (∀ i, l.addr i ≠ z) → y = 0)

theorem at_bit (p : (Fin n → Bool) → Prop) (i : Fin n) (y : K) :
    l.Allowed p (l.addr i) y ↔ y = 0 ∨ y = l.v i := by
  refine ⟨fun h => h.1 i rfl,fun hy => ⟨?_,fun h => (l.apart i h).elim,?_⟩⟩
  · intro j h
    rwa [l.addr.injective h]
  · intro _ h
    exact (h i rfl).elim

end Layout

#print axioms Andreev.NearTable.layout
#print axioms Andreev.NearTable.Layout.code_injective
#print axioms Andreev.NearTable.Layout.symbol_injective
#print axioms Andreev.NearTable.Layout.at_bit

end Andreev.NearTable
