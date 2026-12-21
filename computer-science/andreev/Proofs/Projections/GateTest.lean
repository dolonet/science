import LayerProgram

namespace Andreev.Direct

theorem gate_test {d : ℕ} {F A : Type} [Field F] [CharP F 2] [LinearOrder A]
    (e : A ↪ F) (hd : 0 < d) (t : ℕ) (p q : Packet d F)
    (active : levelAt d t < groupAt d t) (i : Position d) (a b : A)
    (ha : p (lowSite hd t i) false = e a) (hb : p (highSite hd t i) false = e b) :
    let u := lowSite hd t i
    let v := highSite hd t i
    ((∀ c, stepPass e hd t p q u c) ∧ (∀ c, stepPass e hd t p q v c)) ↔
      q u false = e (min a b) ∧ q v false = e (max a b) ∧
        q u true = e a + q u false ∧ q v true = 0 := by
  let u := lowSite hd t i
  let v := highSite hd t i
  change ((∀ c, stepPass e hd t p q u c) ∧ (∀ c, stepPass e hd t p q v c)) ↔ _
  rcases clock_sites hd t i with ⟨huv, _, hlu, hhu, hlv, hhv⟩
  change u ≠ v at huv
  change lowSite hd t u = u at hlu
  change highSite hd t u = v at hhu
  change lowSite hd t v = u at hlv
  change highSite hd t v = v at hhv
  change p u false = e a at ha
  change p v false = e b at hb
  have hlow :
      (∀ c, stepPass e hd t p q u c) ↔
        (∃ x y, q u false = e x ∧ q v false = e y ∧ x ≤ y) ∧
        (q u true = 0 ∨ e b + q u false = 0) := by
    simp [Bool.forall_bool, stepPass, stepTest, stepRead, active, hlu, hhu, sourceValue, hb]
  have hhigh :
      (∀ c, stepPass e hd t p q v c) ↔
        q v false = e a + e b + q u false ∧
        (q v true = 0 ∧ q u true + e a + q u false = 0) := by
    simp [Bool.forall_bool, stepPass, stepTest, stepRead, active, hlv, hhv, huv.symm,
      sourceValue, ha, hb, add_assoc]
  rw [hlow, hhigh]
  constructor
  · rintro ⟨⟨⟨x, y, hx, hy, hxy⟩, hz⟩, hs, hw, hh⟩
    rw [hx] at hz hh
    rw [hx, hy] at hs
    obtain ⟨rfl, rfl, hhelper, hzero⟩ :=
      (comparator_gate e a b x y (q u true) (q v true)).mp ⟨hxy, hs, hz, hw, hh⟩
    exact ⟨hx, hy, hx.symm ▸ hhelper, hzero⟩
  · rintro ⟨hx, hy, hz, hw⟩
    have hg := (comparator_gate e a b (min a b) (max a b) (q u true) (q v true)).mpr
      ⟨rfl, rfl, by simpa only [hx] using hz, hw⟩
    rcases hg with ⟨hxy, hs, hh, hzero, hlast⟩
    exact ⟨⟨⟨min a b, max a b, hx, hy, hxy⟩, by simpa only [hx] using hh⟩,
      by simpa only [hx, hy] using hs, hzero, by simpa only [hx] using hlast⟩

end Andreev.Direct

#print axioms Andreev.Direct.gate_test
