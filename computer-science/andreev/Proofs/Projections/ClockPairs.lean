import PairIndex

namespace Andreev.Direct

abbrev Position (d : ℕ) := Fin (2^d)

variable {d : ℕ}

def lowSite (hd : 0 < d) (t : ℕ) (i : Position d) : Position d :=
  ⟨minIndex (groupAt d t) (levelAt d t) i.val,
    (pair_bound (show levelAt d t < d by unfold levelAt; omega) i.isLt _).1⟩

def highSite (hd : 0 < d) (t : ℕ) (i : Position d) : Position d :=
  ⟨maxIndex (groupAt d t) (levelAt d t) i.val,
    (pair_bound (show levelAt d t < d by unfold levelAt; omega) i.isLt _).2⟩

/-- All four inter-layer reads are shifts. The paired output words
differ in exactly the physical low bit. -/
theorem clock_pairs (hd : 0 < d) (t : ℕ) (i : Position d) :
    let u := lowSite hd t i
    let v := highSite hd t i
    (∀ a : Position d, a = u ∨ a = v → ∀ c : Position d, c = u ∨ c = v →
      Shift (rotated d t a.val) (rotated d (t+1) c.val)) ∧
    ∀ k : Fin d, (rotated d (t+1) u.val k ≠ rotated d (t+1) v.val k ↔ k.val = 0) := by
  let j := levelAt d t
  let b := i.val / 2^(j+1)
  let r := i.val % 2^j
  have hr : r < 2^j := Nat.mod_lt _ (by positivity)
  have read := rotated_pair hd t b r hr
  have step : ∀ a, a = firstIndex j i.val ∨ a = secondIndex j i.val →
      ∀ c, c = firstIndex j i.val ∨ c = secondIndex j i.val →
      Shift (rotated d t a) (rotated d (t+1) c) := by
    simpa only [firstIndex,secondIndex,b,r,j, Nat.add_assoc] using read.1
  have diff : ∀ k : Fin d, (rotated d (t+1) (firstIndex j i.val) k ≠
      rotated d (t+1) (secondIndex j i.val) k ↔ k.val = 0) := by
    simpa only [firstIndex,secondIndex,b,r,j, Nat.add_assoc] using read.2
  have opt := pair_options (groupAt d t) j i.val
  dsimp only [lowSite,highSite]
  constructor
  · intro a ha c hc
    apply step
    · rcases ha with rfl | rfl <;> simp only [j] at opt <;> dsimp only [j] <;> tauto
    · rcases hc with rfl | rfl <;> simp only [j] at opt <;> dsimp only [j] <;> tauto
  · intro k
    simp only [j] at opt diff
    rcases opt with ⟨l,r'⟩ | ⟨l,r'⟩
    · rw [l,r']; exact diff k
    · rw [l,r',ne_comm]; exact diff k

#print axioms clock_pairs

end Andreev.Direct
