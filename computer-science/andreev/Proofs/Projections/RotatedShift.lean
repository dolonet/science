import SlotRotation
import CompareDigits

namespace Andreev.Direct

theorem rotated_injective {d : ℕ} (t : ℕ) :
    Function.Injective (fun i : Fin (2^d) => rotated d t i.val) := by
  intro i j eq
  apply Fin.ext
  apply bits_injective i.isLt j.isLt
  intro k hk
  let f (z : Fin d) : Fin d := ⟨slot d t z.val,Nat.mod_lt _ (by omega)⟩
  have inj : Function.Injective f :=
    fun a b h => slot_injective t (congrArg Fin.val h)
  obtain ⟨z,hz⟩ := Finite.surjective_of_injective inj (⟨k,hk⟩ : Fin d)
  have he : slot d t z.val = k := congrArg Fin.val hz
  have e : rotated d t i.val z = rotated d t j.val z := congrFun eq z
  simpa only [rotated,he] using e

theorem rotated_shift {d : ℕ} (hd : 0 < d) (t u v : ℕ)
    (same : ∀ k, k ≠ levelAt d t → u.testBit k = v.testBit k) :
    Shift (rotated d t u) (rotated d (t+1) v) := by
  intro i j step
  have ne : slot d (t+1) j.val ≠ levelAt d t := by
    intro he
    have e : j = (⟨0,hd⟩ : Fin d) := slot_injective (t+1) (he.trans (slot_low hd t).symm)
    have h : j.val = 0 := congrArg Fin.val e
    omega
  unfold rotated
  rw [← slot_step t i j step]
  exact (same _ ne).symm

theorem rotated_pair {d : ℕ} (hd : 0 < d) (t b r : ℕ) (hr : r < 2 ^ levelAt d t) :
    let j := levelAt d t
    let u := 2^(j+1)*b+r
    let v := 2^(j+1)*b+(r+2^j)
    (∀ a, a = u ∨ a = v → ∀ c, c = u ∨ c = v →
      Shift (rotated d t a) (rotated d (t+1) c)) ∧
    ∀ k : Fin d, (rotated d (t+1) u k ≠ rotated d (t+1) v k ↔ k.val = 0) := by
  obtain ⟨low,high,eq⟩ := compare_digits (levelAt d t) b r hr
  dsimp only
  constructor
  · intro a ha c hc
    apply rotated_shift hd
    intro k hk
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
    · rfl
    · exact eq k hk
    · exact (eq k hk).symm
    · rfl
  · intro k
    unfold rotated
    constructor
    · intro ne
      have e := of_not_not fun h => ne (eq _ h)
      have same : k = (⟨0,hd⟩ : Fin d) := slot_injective (t+1) (e.trans (slot_low hd t).symm)
      exact congrArg Fin.val same
    · intro h
      rw [h,slot_low hd t,low,high]
      decide

#print axioms rotated_injective
#print axioms rotated_shift
#print axioms rotated_pair

end Andreev.Direct
