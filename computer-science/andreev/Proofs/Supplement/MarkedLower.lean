import MarkedWiring
import MarkedCompose
import MarkedHard
import Trim

namespace Andreev.Marked

open Andreev.Network Andreev.Routing

/-- The placement returned by the routing construction is a marked minor model. -/
theorem trim_model {V E I K : Type} [Field K] [DecidableEq K] {H : Graph V E I}
    {c : K} {F : Finset (Option K)} {m : ℕ} (hm : F.card ≤ m)
    (M : CopyMap H (trimLeft F (orb 1) (orb c)) (trimRight F (orb 1) (orb c))) :
    Nonempty (Model H LEnd (REnd c) m) := by
  let l : ↥(F.image (orb 1)) ↪ Finset (Option K) := ⟨Subtype.val, Subtype.val_injective⟩
  let r : ↥(F.image (orb c)) ↪ Finset (Option K) := ⟨Subtype.val, Subtype.val_injective⟩
  exact ⟨⟨_, ↥F, inferInstance, by simpa using hm, ⟨Subtype.val, Subtype.val_injective⟩,
    l.sumMap r, trimLeft F (orb 1) (orb c), trimRight F (orb 1) (orb c),
    fun _ => rfl, fun _ => rfl, M⟩⟩

theorem cycle_size {r : ℕ} (hr : 0 < r) (σ : Equiv.Perm (Fin r)) :
    size (device (cycleGraph hr σ)) = 9 + 85*(2*r) := by
  rw [device_size]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

/-- One matching works for every field in the polynomial range and every
nonzero parameter. The cost counts all retained addresses. -/
theorem placement_lower (A r : ℕ) (hr : 0 < r) (hlog : 128 ≤ Nat.log 2 (2*r))
    (hsize : 128*(36*A+3) ≤ 2*r) :
    ∃ σ : Equiv.Perm (Fin r), let G := device (cycleGraph hr σ)
      let N := size G
      N = 9 + 85*(2*r) ∧
      ∀ (K : Type) [Field K] [DecidableEq K] [Fintype K], Fintype.card K ≤ N^A →
        ∀ c : K, c ≠ 0 → ∀ F : Finset (Option K),
        CopyMap G (trimLeft F (orb 1) (orb c)) (trimRight F (orb 1) (orb c)) →
          N * Nat.log 2 N < 1024000 * F.card := by
  obtain ⟨σ,hard⟩ := hard_matching A r hr hlog hsize
  refine ⟨σ,cycle_size hr σ,?_⟩
  intro K _ _ _ hK c hc F M
  let H := cycleGraph hr σ
  let N := size (device H)
  have hn : N = 9 + 85*(2*r) := cycle_size hr σ
  have up : N ≤ 1000*(2*r) := by omega
  have small := size_log_le N _ (by omega) up hlog
  have large : 2*r * Nat.log 2 (2*r) / 512 < F.card := by
    by_contra! h
    obtain ⟨minor⟩ := device_minor H
    obtain ⟨outer⟩ := trim_model h M
    exact hard _ Fintype.card_pos (hK.trans (Nat.pow_le_pow_left up _))
      ⟨K, inferInstance, inferInstance, inferInstance, rfl, c, hc, minor.trans outer⟩
  change N * Nat.log 2 N < _
  omega

#print axioms trim_model
#print axioms cycle_size
#print axioms placement_lower

end Andreev.Marked
