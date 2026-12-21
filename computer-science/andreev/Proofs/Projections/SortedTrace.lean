import PacketTrace

namespace Andreev.Direct

private theorem value_trace_nat {d M : ℕ} (hd : 0 < d)
    (x : Position d → Fin (M+1)) (y : ℕ → ℕ)
    (start : ∀ i, (x i).val = y i.val) (t : ℕ) (i : Position d) :
    (valueTrace hd x t i).val = history d y t i.val := by
  induction t generalizing i with
  | zero => exact start i
  | succ t ih => exact step_values_nat hd t (valueTrace hd x t) (history d y t) ih i

theorem sorted_trace {F : Type} [Field F] {d M : ℕ} (e : Fin (M+1) ↪ F)
    (hd : 0 < d) (x : Position d → Fin (M+1)) (y z : ℕ → ℕ)
    (start : ∀ i, (x i).val = y i.val) (sorted : InOrder (2^d) false z) :
    (∀ i : Position d, ∃ a : Fin (M+1),
      traceArray e hd x (Fin.last (d^2),i,false) = e a ∧ a.val = z i.val) ↔
      SameBag (2^d) y z := by
  have packet (i : Position d) :
      traceArray e hd x (Fin.last (d^2),i,false) = e (valueTrace hd x (d^2) i) :=
    packet_value e hd x (d^2) i
  have value (i : Position d) : (valueTrace hd x (d^2) i).val = sortLayers d y i.val := by
    rw [value_trace_nat hd x y start, sort_schedule hd y]
  rw [← sort_target y z sorted]
  constructor
  · intro final i hi
    obtain ⟨a, ha, haz⟩ := final ⟨i, hi⟩
    rw [packet] at ha
    exact (value ⟨i, hi⟩).symm.trans ((congrArg Fin.val (e.injective ha)).trans haz)
  · intro final i
    exact ⟨valueTrace hd x (d^2) i, packet i, (value i).trans (final i.val i.isLt)⟩

#print axioms Andreev.Direct.sorted_trace

end Andreev.Direct
