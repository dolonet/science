import Grid.LBankBasic

/-! Arithmetic in place. The left input becomes the output,
and all earlier registers survive. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def Writes (p : Script r) (src : Tape) (w b : ℕ) (v : File r) (n : ℕ) :=
  ∃ u : File r, Fits u w ∧ Same b v u ∧ u (reg b) = n ∧ Changes p src w v [] u

def Realizes (p : Script r) (b j : ℕ) (f : ℕ → ℕ → ℕ) :=
  ∀ (src : Tape) (w : ℕ) (v : File r), 0 < w → Fits v w → b < r →
    f (v (reg b)) (v (reg j)) < 2^w → Writes p src w b v (f (v (reg b)) (v (reg j)))

def plus (b j : ℕ) : Script r := addFrom (reg b) (reg j) (tmp 0)
def minus (b j : ℕ) : Script r := subFrom (reg b) (reg j) (tmp 0)
def mul (b j : ℕ) : Script r := times (reg b) (reg b) (reg j) (tmp 0) (tmp 1) (tmp 2)

theorem plus_spec (b j : ℕ) : Realizes (plus (r:=r) b j) b j Nat.add := by
  intro src w v _ hv hb hf
  refine ⟨_,updates_fit (updates_fit hv (reg b) _ hf) (tmp 0) 0 (Nat.two_pow_pos w),
    ?_,?_,addFrom_changes src w v hv (reg_tmp b 0) (reg_tmp j 0) hf⟩
  · intro i hi
    simp [reg_tmp,reg_ne (hi.trans hb) hb hi.ne]
  · simp [reg_tmp]

theorem minus_spec (b j : ℕ) : Realizes (minus (r:=r) b j) b j Nat.sub := by
  intro src w v _ hv hb hf
  refine ⟨_,updates_fit (updates_fit hv (reg b) _ hf) (tmp 0) 0 (Nat.two_pow_pos w),
    ?_,?_,subFrom_changes src w v hv (reg_tmp b 0) (reg_tmp j 0)⟩
  · intro i hi
    simp [reg_tmp,reg_ne (hi.trans hb) hb hi.ne]
  · simp [reg_tmp]

theorem mul_spec (b j : ℕ) : Realizes (mul (r:=r) b j) b j Nat.mul := by
  intro src w v _ hv hb hf
  obtain ⟨u,hu,ho,hs,he⟩ := times_changes src w v hv (reg_tmp b 0) (reg_tmp b 1)
    (reg_tmp b 2) (tmp_inj.ne (by decide)) (tmp_inj.ne (by decide)) (tmp_inj.ne (by decide))
    (reg_tmp b 0) (reg_tmp j 1) (reg_tmp j 0) hf
  exact ⟨u,hu,fun i hi => hs _ (reg_ne (hi.trans hb) hb hi.ne) (reg_tmp _ _) (reg_tmp _ _)
    (reg_tmp _ _),ho,he⟩

end Grid.LBank
