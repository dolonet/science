import Grid.RegisterPacket

/-! A path state fits in a single register of polynomial magnitude.
The three control states are disjoint from all packed cursor records. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

def radix (m : ℕ) := 2*m+1

def pack (m a b r c : ℕ) := 3 + (a + radix m * (b + radix m * (r + radix m * c)))

def encodeState {m : ℕ} : CallState m → ℕ
  | .inl z => z.val
  | .inr (j,k,r,c) => pack m j.val k.val r.val c.toNat

def ceiling (m : ℕ) := pack m (2*m) (2*m) (2*m) 1

theorem state_bound {m : ℕ} (st : CallState m) : encodeState st ≤ ceiling m := by
  rcases st with z|⟨j,k,r,c⟩
  · exact z.isLt.le.trans (Nat.le_add_right 3 _)
  · exact Nat.add_le_add_left (Nat.add_le_add j.isLt.le
      (Nat.mul_le_mul_left _ (Nat.add_le_add k.isLt.le
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.le_of_lt_succ r.isLt)
      (Nat.mul_le_mul_left _ (Bool.toNat_le c))))))) _

variable {m j k r c : ι → ℕ}

theorem radix_code (h : Have C m) : Have C (fun i => radix (m i)) :=
  ((Have.const 2).mul h).add (Have.const 1)

theorem pack_code (hm : Have C m) (hj : Have C j) (hk : Have C k) (hr : Have C r) (hc : Have C c) :
    Have C (fun i => pack (m i) (j i) (k i) (r i) (c i)) := by
  have hd := radix_code hm
  exact (Have.const 3).add (hj.add (hd.mul (hk.add (hd.mul (hr.add (hd.mul hc))))))

theorem ceiling_code (hm : Have C m) : Have C (fun i => ceiling (m i)) := by
  have h := (Have.const 2).mul hm
  exact pack_code hm h h h (Have.const 1)

theorem unpack {d j k : ι → ℕ} (hd : Have C d)
    (h : Have C (fun i => j i + d i * k i)) (hj : ∀ i, j i < d i) :
    Have C j ∧ Have C k := by
  constructor
  · apply (h.mod hd).congr
    intro i; rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hj i)]
  · apply (h.div hd).congr
    intro i
    rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt (hj i)),Nat.div_eq_of_lt (hj i),zero_add]

theorem unpack_code {j k : ∀ i, Cursor (m i)} {r : ∀ i, CallFuel (m i)} {c : ι → Bool}
    (hm : Have C m) (h : Have C (fun i =>
      pack (m i) (j i).val (k i).val (r i).val (c i).toNat)) :
    Have C (fun i => (j i).val) ∧ Have C (fun i => (k i).val) ∧
    Have C (fun i => (r i).val) ∧ Test C c := by
  let d i := radix (m i)
  let t i := (r i).val + d i * (c i).toNat
  let u i := (k i).val + d i * t i
  have hh : Have C (fun i => (j i).val + d i * u i) :=
    (h.sub (Have.const 3)).congr (by intro i; simp [pack,u,d,t])
  have hd := radix_code hm
  obtain ⟨hj,hu⟩ := unpack (k:=u) (j:=fun i => (j i).val) hd hh
    (fun i => Nat.lt_succ_of_lt (j i).isLt)
  obtain ⟨hk,ht⟩ := unpack (k:=t) (j:=fun i => (k i).val) hd hu
    (fun i => Nat.lt_succ_of_lt (k i).isLt)
  obtain ⟨hr,hc⟩ := unpack (k:=fun i => (c i).toNat) (j:=fun i => (r i).val) hd ht
    (fun i => (r i).isLt)
  exact ⟨hj,hk,hr,hc⟩

end Grid.Register
