import Grid.GuardRunFields

/-! Measured tail loops used by geometric rescans. Each loop
accumulates the charge as it goes, including an early failure. -/
namespace Grid.GuardRun
open Grid.Complexity.CookTableau (Scan)
open Grid.RectReader Grid.ScanDigits Grid.BookTape
open Grid.Physical.Direct (scanAll)

def allAux (p : ℕ → Scan Bool) : ℕ → ℕ → Scan Bool
  | 0,c => ⟨true,c+1⟩
  | n+1,c =>
    let z := p n
    if z.value then allAux p n (c+z.visits+1) else ⟨false,c+z.visits+1⟩

def allScan (p : ℕ → Scan Bool) (n : ℕ) := allAux p n 0

theorem allAux_value (p : ℕ → Scan Bool) (n c : ℕ) :
    (allAux p n c).value = scanAll (fun i => (p i).value) n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    simp only [allAux,scanAll]
    split
    · exact ih _
    · rfl

@[simp] theorem allScan_value (p : ℕ → Scan Bool) (n : ℕ) :
    (allScan p n).value = scanAll (fun i => (p i).value) n := allAux_value ..

theorem allAux_visits (p : ℕ → Scan Bool) (n c K : ℕ) (h : ∀ i < n, (p i).visits ≤ K) :
    (allAux p n c).visits ≤ c+n*(K+1)+1 := by
  induction n generalizing c with
  | zero => simp [allAux]
  | succ n ih =>
    have hp := h n (Nat.lt_succ_self _)
    rw [allAux,Nat.succ_mul n (K+1)]
    dsimp only
    split
    · exact (ih _ (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))).trans (by omega)
    · dsimp only
      have hn := Nat.zero_le (n*(K+1))
      omega

theorem allScan_visits (p : ℕ → Scan Bool) (n K : ℕ) (h : ∀ i < n, (p i).visits ≤ K) :
    (allScan p n).visits ≤ n*(K+1)+1 := by
  simpa only [allScan,zero_add] using allAux_visits p n 0 K h

def maxAux (p : ℕ → Scan ℕ) : ℕ → ℕ → ℕ → Scan ℕ
  | 0,a,c => ⟨a,c+1⟩
  | n+1,a,c =>
    let z := p n
    maxAux p n (max a z.value) (c+z.visits+1)

theorem maxAux_value (p : ℕ → Scan ℕ) (n a c : ℕ) :
    (maxAux p n a c).value = maxLoop (fun i => (p i).value) n a := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih => exact ih _ _

theorem maxAux_visits (p : ℕ → Scan ℕ) (n a c K : ℕ) (h : ∀ i < n, (p i).visits ≤ K) :
    (maxAux p n a c).visits ≤ c+n*(K+1)+1 := by
  induction n generalizing a c with
  | zero => simp [maxAux]
  | succ n ih =>
    have hp := h n (Nat.lt_succ_self _)
    rw [maxAux,Nat.succ_mul n (K+1)]
    exact (ih _ _ (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))).trans (by omega)

def productAux (p : ℕ → Scan ℕ) (cap : ℕ) : ℕ → ℕ → ℕ → Scan (Option ℕ)
  | 0,a,c => ⟨if a ≤ cap then some a else none,c+1⟩
  | n+1,a,c =>
    let z := p n
    let b := a*z.value
    if b ≤ cap then productAux p cap n b (c+z.visits+2) else ⟨none,c+z.visits+2⟩

theorem productAux_value (p : ℕ → Scan ℕ) (cap n a c : ℕ) :
    (productAux p cap n a c).value = productFits (fun i => (p i).value) cap n a := by
  induction n generalizing a c with
  | zero => rfl
  | succ n ih =>
    simp only [productAux,productFits]
    split
    · exact ih _ _
    · rfl

theorem productAux_visits (p : ℕ → Scan ℕ) (cap n a c K : ℕ) (h : ∀ i < n, (p i).visits ≤ K) :
    (productAux p cap n a c).visits ≤ c+n*(K+2)+1 := by
  induction n generalizing a c with
  | zero => simp [productAux]
  | succ n ih =>
    have hp := h n (Nat.lt_succ_self _)
    rw [productAux,Nat.succ_mul n (K+2)]
    dsimp only
    split
    · exact (ih _ _ (fun j hj => h j (hj.trans (Nat.lt_succ_self _)))).trans (by omega)
    · dsimp only
      have hn := Nat.zero_le (n*(K+2))
      omega

end Grid.GuardRun
