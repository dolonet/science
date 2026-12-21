import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Field.IsField
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Defs
import Andreev.Projection

/-! A concrete field for the three-row switch. We use X^3 = X + 1 and
verify the field axioms directly. No assumption of existence or splitting. -/
namespace DG285

structure K27 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
  deriving DecidableEq

namespace K27

def coords : K27 ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.a,x.b,x.c)
  invFun x := ⟨x.1,x.2.1,x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype K27 := Fintype.ofEquiv _ coords.symm

theorem card : Fintype.card K27 = 27 := by
  rw [Fintype.card_congr coords, Fintype.card_prod, Fintype.card_prod, ZMod.card]

instance : Zero K27 := ⟨⟨0,0,0⟩⟩
instance : One K27 := ⟨⟨1,0,0⟩⟩
instance : Neg K27 := ⟨fun x => ⟨-x.a,-x.b,-x.c⟩⟩
instance : Add K27 := ⟨fun x y => ⟨x.a+y.a,x.b+y.b,x.c+y.c⟩⟩

def times (x y : K27) : K27 :=
  ⟨x.a*y.a + x.c*y.b + x.b*y.c,
   x.b*y.a + (x.a+x.c)*y.b + (x.b+x.c)*y.c,
   x.c*y.a + x.b*y.b + (x.a+x.c)*y.c⟩

instance : Mul K27 := ⟨times⟩

private theorem eq_of_coords {x y : K27}
    (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) : x = y := by
  cases x; cases y; congr

private theorem components (x y : K27) :
    (x*y).a = x.a*y.a + x.c*y.b + x.b*y.c ∧
    (x*y).b = x.b*y.a + (x.a+x.c)*y.b + (x.b+x.c)*y.c ∧
    (x*y).c = x.c*y.a + x.b*y.b + (x.a+x.c)*y.c := ⟨rfl,rfl,rfl⟩
private theorem plus (x y : K27) :
    (x+y).a = x.a+y.a ∧ (x+y).b = x.b+y.b ∧ (x+y).c = x.c+y.c := ⟨rfl,rfl,rfl⟩

instance ring27 : CommRing K27 := by
  apply CommRing.ofMinimalAxioms
  · intro x y z; apply eq_of_coords <;> exact add_assoc _ _ _
  · intro x; apply eq_of_coords <;> exact zero_add _
  · intro x; apply eq_of_coords <;> exact add_left_neg _
  · intro x y z; apply eq_of_coords <;> simp only [components] <;> ring
  · intro x y; apply eq_of_coords <;> simp only [components] <;> ring
  · intro x; apply eq_of_coords <;> simp only [components, show (1 : K27).a = 1 from rfl,
      show (1 : K27).b = 0 from rfl, show (1 : K27).c = 0 from rfl] <;> ring
  · intro x y z; apply eq_of_coords <;> simp only [components, plus] <;> ring

/-- Adjugate column of the linear map 'multiply by x', times its determinant.
In the prime subfield each nonzero determinant is its own inverse. -/
def inverse (x : K27) : K27 :=
  let u := (x.a+x.c)^2 - x.b*(x.b+x.c)
  let v := x.c^2 - x.a*x.b
  let w := x.b^2 - x.c*(x.a+x.c)
  let t := x.a*u + x.c*v + x.b*w
  ⟨t*u,t*v,t*w⟩

set_option maxHeartbeats 1000000 in
private theorem inv_cases : ∀ a b c : ZMod 3, let x := K27.mk a b c
    x ≠ 0 → x * inverse x = 1 := by decide

theorem fieldProof : IsField K27 where
  exists_pair_ne := ⟨0,1,by decide⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    rintro ⟨a,b,c⟩ h
    exact ⟨_,inv_cases a b c h⟩

noncomputable instance field27 : Field K27 := fieldProof.toField

theorem three : (3 : K27) = 0 := by decide
end K27

/-- Exact integer version of the strict inequality 4 d² log₂(q) < q
for positive q. The logarithm rewrite itself is not part of this module. -/
def strictCap (q d : ℕ) : Prop := q ^ (4 * d^2) < 2 ^ q

theorem strict27 (d : ℕ) : strictCap (Fintype.card K27) d ↔ d ≤ 1 := by
  rw [K27.card]
  unfold strictCap
  constructor
  · intro h
    by_contra hn
    have e : 2 ≤ d := by omega
    have lo : 16 ≤ 4*d^2 := Nat.mul_le_mul_left 4 (show 4 ≤ d^2 by
      rw [sq]
      exact Nat.mul_le_mul e e)
    exact (by decide : ¬ (27^16 < (2:ℕ)^27)) ((Nat.pow_le_pow_right (by decide) lo).trans_lt h)
  · intro h
    have hd : d = 0 ∨ d = 1 := by omega
    rcases hd with rfl | rfl <;> decide

#print axioms K27.card
#print axioms K27.fieldProof
#print axioms K27.three
#print axioms strict27
end DG285
