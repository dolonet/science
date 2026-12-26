import Grid.Router

/-! Flatten the incidence array. Codes 0 and 1 are constants. Input port i
has wire code i+2. The address map is injective and has no unused slots. -/
namespace Grid.Routing
open Grid.Complexity Grid.Complexity.Projection Expr ThreeSAT

def code {α : Type} (addr : α → ℕ) : Wire α → ℕ
  | .inl b => flag b
  | .inr p => 2 + addr p

theorem flag_lt (b : Bool) : flag b < 2 := by cases b <;> decide
theorem slot_lt (b : Slot) : slotCode b < 3 := by rcases b with _|(_|_) <;> decide

theorem flatten {a b x y N : ℕ} (hx : x < N) (hy : y < N)
    (e : N*a+x = N*b+y) : a = b ∧ x = y := by
  obtain h|h|h := lt_trichotomy a b
  · have := Nat.mul_le_mul_left N h
    rw [Nat.mul_succ] at this
    omega
  · subst b; exact ⟨rfl,by omega⟩
  · have := Nat.mul_le_mul_left N h
    rw [Nat.mul_succ] at this
    omega

def addr (s : Shape) (p : Port s) :=
  2 * (s.1 * (3 * p.1.val + slotCode p.2.1) + p.2.2.1.val) + flag p.2.2.2

theorem addr_injective (s : Shape) : Function.Injective (addr s) := by
  rintro ⟨i,r,x,b⟩ ⟨j,t,y,c⟩ he
  obtain ⟨h,hb⟩ := flatten (flag_lt b) (flag_lt c) he
  obtain ⟨h,hx⟩ := flatten x.isLt y.isLt h
  obtain ⟨hi,hr⟩ := flatten (slot_lt r) (slot_lt t) h
  have eb : b = c := by cases b <;> cases c <;> simp [flag] at hb ⊢
  have er : r = t := by rcases r with _|(_|_) <;> rcases t with _|(_|_) <;>
    simp [slotCode] at hr ⊢
  change i.val = j.val at hi
  rw [eb,er,Fin.ext hi,Fin.ext hx]

theorem addr_lt (s : Shape) (p : Port s) : addr s p < 6*s.2*s.1 := by
  have hi := p.1.isLt
  have hr := slot_lt p.2.1
  have hx := p.2.2.1.isLt
  have hb := flag_lt p.2.2.2
  have h := Nat.mul_le_mul_left s.1
    (show (3*p.1.val + slotCode p.2.1)+1 ≤ 3*s.2 by omega)
  rw [Nat.mul_add s.1 _ 1,mul_one] at h
  rw [show 6*s.2*s.1 = 2*(s.1*(3*s.2)) by ring]
  unfold addr
  omega

theorem addr_exact (s : Shape) :
    Finset.univ.image (addr s) = Finset.range (6*s.2*s.1) := by
  apply Finset.eq_of_subset_of_card_le
  · exact Finset.image_subset_iff.mpr (fun p _ => Finset.mem_range.mpr (addr_lt s p))
  · rw [Finset.card_image_of_injective _ (addr_injective s),Finset.card_univ,Finset.card_range]
    simp [Port,Slot,Literal,Fintype.card_prod,Fintype.card_option]
    nlinarith

theorem read_encoded {α : Type} (A : α → ℕ) (x : α → Bool)
    (raw : ℕ → Bool) (h : ∀ i, raw (A i) = x i) (w : Wire α) :
    (if code A w < 2 then decide (code A w = 1) else raw (code A w - 2)) =
      Projection.read x w := by
  rcases w with b|p
  · cases b <;> rfl
  · simp [code,Projection.read,h,Nat.add_sub_cancel_left]

end Grid.Routing
