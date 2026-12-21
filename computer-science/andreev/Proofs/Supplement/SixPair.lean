import SixPlanes

namespace Andreev.SixCheck

structure PairPlane where
  lo : TenPlane
  hi : TenPlane

namespace PairPlane

def read (u : PairPlane) (i : ℕ) := pair (u.lo.read i) (u.hi.read i)

def add (u v : PairPlane) : PairPlane := ⟨u.lo.add v.lo,u.hi.add v.hi⟩

def mul (u v : PairPlane) : PairPlane :=
  let p := u.lo.mul v.lo
  let r := u.hi.mul v.hi
  ⟨p.add r.xt.xt.xt.xt.xt.xt.xt, ((u.lo.add u.hi).mul (v.lo.add v.hi)).add p⟩

theorem read_lt (u : PairPlane) (i : ℕ) : u.read i < 1048576 := by
  have := u.lo.read_lt i
  have := u.hi.read_lt i
  dsimp only [read,pair]
  omega

variable {K : Type*} [Field K] [CharP K 2]

theorem val (a b : K) (u : PairPlane) (i : ℕ) :
    kval a b (u.read i) = fval a (u.lo.read i) + b*fval a (u.hi.read i) :=
  kval_pair a b (u.lo.read_lt i) _

theorem val_add (a b : K) (u v : PairPlane) (i : ℕ) :
    kval a b ((u.add v).read i) = kval a b (u.read i) + kval a b (v.read i) := by
  simp only [val,add,TenPlane.fval_add]
  ring

theorem val_mul (a b : K) (ha : a^10 = a^3+1) (hb : b^2 + b = a^7)
    (u v : PairPlane) (i : ℕ) :
    kval a b ((u.mul v).read i) = kval a b (u.read i) * kval a b (v.read i) := by
  simp only [val,mul,TenPlane.fval_add,TenPlane.fval_xt a ha,TenPlane.fval_mul a ha]
  have two : (2 : K) = 0 := CharTwo.two_eq_zero
  have h : ∀ x : K, a*(a*(a*(a*(a*(a*(a*x)))))) = (b^2+b)*x := by
    intro x
    rw [hb]
    ring
  rw [h]
  ring_nf
  simp only [two,zero_mul,mul_zero,add_zero,zero_add]

end PairPlane

#print axioms PairPlane.read_lt
#print axioms PairPlane.val
#print axioms PairPlane.val_add
#print axioms PairPlane.val_mul

end Andreev.SixCheck
