import Grid.RClassBridge
import Grid.WireTargets
import Grid.BudgetVerifyRaw
import Grid.FiniteRange

/-! A realized verifier enforces its exact certificate limit itself.
An enclosing polynomial guess bound may therefore use a larger,
simpler expression in the input length. -/
namespace Grid.RClass
open FiniteProgram FiniteProgram.Realized
open Physical

abbrev Bits := List Bool

theorem np_congr {f g : Languages.Language} (h : ∀ x, f x ↔ g x) :
    Languages.InNP f ↔ Languages.InNP g := by
  have he : f = g := funext (fun x => propext (h x))
  rw [he]

theorem p_congr {f g : Languages.Language} (h : ∀ x, f x ↔ g x) :
    Languages.InP f ↔ Languages.InP g := by
  have he : f = g := funext (fun x => propext (h x))
  rw [he]

def guarded (cap : ℕ → ℕ) (f : Bits × Bits → Bool) (z : Bits × Bits) : Bool :=
  decide (z.2.length ≤ cap z.1.length) && f z

theorem guarded_code {cap : ℕ → ℕ} (hc : Realized (fun x : Bits => cap x.length))
    {f : Bits × Bits → Bool} (hf : Realized f) : Realized (guarded cap f) :=
  (snd.len.le (hc.comp fst)).and hf

theorem guarded_spec (cap : ℕ → ℕ) (f : Bits × Bits → Bool) (x w : Bits) :
    guarded cap f (x,w) = true ↔ w.length ≤ cap x.length ∧ f (x,w) = true := by
  simp only [guarded,Bool.and_eq_true,decide_eq_true_eq]

theorem guarded_over_limit (cap : ℕ → ℕ) (f : Bits × Bits → Bool) (x w : Bits)
    (h : cap x.length < w.length) : guarded cap f (x,w) = false := by
  simp [guarded,decide_eq_false (not_le_of_gt h)]

theorem guarded_language (bridge : WitnessBridge) {cap : ℕ → ℕ}
    (hc : Realized (fun x : Bits => cap x.length)) {f : Bits × Bits → Bool} (hf : Realized f)
    (K d : ℕ) (bound : ∀ M, cap M ≤ K*(M+1)^d) :
    Languages.InNP (fun x => ∃ w : Bits, w.length ≤ cap x.length ∧ f (x,w) = true) := by
  apply (np_congr ?_).mp (bridge K d (guarded_code hc hf))
  intro x
  constructor
  · rintro ⟨w,_,hw⟩
    exact ⟨w,(guarded_spec cap f x w).mp hw⟩
  · rintro ⟨w,h,hf⟩
    exact ⟨w,h.trans (bound x.length),(guarded_spec cap f x w).mpr ⟨h,hf⟩⟩

theorem wire_limit_code (g : ℕ) :
    Realized (fun x : Bits => Wire.certificateLimit x.length g) := by
  let L : Bounded (fun x : Bits => x.length) := Bounded.len ident
  let a := ((Bounded.const 2).mul L).add (Bounded.const 4)
  let b := ((Bounded.const 4).mul L).add (Bounded.const 3)
  let c := (L.add (Bounded.const 4)).pow g
  exact ((a.mul b).mul c).val

theorem wire_limit_le (g M : ℕ) :
    Wire.certificateLimit M g ≤ (16*4^g)*(M+1)^(g+2) := by
  calc
    Wire.certificateLimit M g ≤ (4*(M+1))*(4*(M+1))*(4*(M+1))^g := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
        (Nat.pow_le_pow_left (by omega) g)
    _ = (16*4^g)*(M+1)^(g+2) := by
      rw [mul_pow,pow_add,pow_two]
      ring

theorem budget_limit_code : Realized (fun x : Bits => BudgetVerify.cap x.length) := by
  let L : Bounded (fun x : Bits => x.length) := Bounded.len ident
  exact (L.mul (((Bounded.const 2).mul L).add (L.mul L))).val

theorem budget_limit_le (M : ℕ) : BudgetVerify.cap M ≤ 3*(M+1)^3 := by
  have H : M*(2*M+M*M) ≤ (M+1)*(3*((M+1)*(M+1))) := by
    apply Nat.mul_le_mul (Nat.le_succ M)
    nlinarith
  unfold BudgetVerify.cap
  apply H.trans_eq
  ring

end Grid.RClass
