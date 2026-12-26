import Grid.RGuardHeader

/-! Universal tests and maxima by bounded scans. The index is held
in the loop frame and the scan never stores a list of results. -/
namespace Grid.Register.RGuard

open Physical.Direct RectReader
variable {ι : Type} {C : Context ι} {n b : ι → ℕ}

theorem scanAll_code (hn : Have C n)
    {f : ι → ℕ → Bool} (hf : ∀ (v : ι → ℕ → ℕ),
      Test (frame C n v) (fun z => f z.1 z.2.val)) :
    Test C (fun i => scanAll (f i) (n i)) := by
  let v (i : ι) (j : ℕ) := (scanAll (f i) j).toNat
  have ha := current C n v
  exact hn.loop (Have.const 1) v (Have.const 1)
    ((hf v).branch ha (Have.const 0) |>.congr (by
      intro z
      have h : v z.1 (z.2.val+1) = ((if f z.1 z.2.val then scanAll (f z.1) z.2.val else false) : Bool).toNat := rfl
      rw [h]; cases f z.1 z.2.val <;> rfl))
    (fun i j _ => Bool.toNat_le (scanAll (f i) (j+1)))

def maxScan (f : ℕ → ℕ) (n : ℕ) : ℕ := iterate (fun j a => max a (f j)) 0 n

theorem maxScan_le (f : ℕ → ℕ) (b n : ℕ) :
    maxScan f n ≤ b ↔ ∀ j < n, f j ≤ b := by
  induction n with
  | zero => simp [maxScan,iterate]
  | succ n ih =>
    change max (maxScan f n) (f n) ≤ b ↔ _
    rw [max_le_iff,ih]
    exact ⟨fun h j hj => if e : j = n then e ▸ h.2 else h.1 j (by omega),
      fun h => ⟨fun j hj => h j (by omega),h n (by omega)⟩⟩

theorem maxScan_eq (f : ℕ → ℕ) (n : ℕ) : maxScan f n = maxLoop f n 0 := by
  apply le_antisymm
  · rw [maxScan_le]
    have he := (maxLoop_le f n 0 (maxLoop f n 0)).mp le_rfl
    exact he.2
  · rw [maxLoop_le]
    exact ⟨Nat.zero_le _,(maxScan_le f (maxScan f n) n).mp le_rfl⟩

theorem maxScan_code (hn : Have C n) (hb : Have C b)
    {f : ι → ℕ → ℕ} (hf : ∀ (v : ι → ℕ → ℕ),
      Have (frame C n v) (fun z => f z.1 z.2.val)) (hle : ∀ i j, j < n i → f i j ≤ b i) :
    Have C (fun i => maxScan (f i) (n i)) := by
  let v (i : ι) := maxScan (f i)
  exact hn.loop hb v (Have.const 0) ((current C n v).max (hf v))
    (fun i j hj => (maxScan_le (f i) (b i) (j+1)).mpr (fun k hk => hle i k (by omega)))

end Grid.Register.RGuard
