import TracePick
import DirectUniversal
import TraceGapTime
import PanelGap

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, Algebra Bit (K i)]
  {k : ∀ i, Numbering (K i)} {m s cap : I → ℕ} {B : ℕ}

theorem TraceSolution.Small.mono {L : Type} [Field L] [Algebra Bit L] {s k B M : ℕ}
    {r : TraceSolution L s k} (h : r.Small B) (le : B ≤ M) : r.Small M := by
  intro p
  obtain ⟨g,bound,C,correct⟩ := h p
  exact ⟨g,bound.trans (Nat.mul_le_mul_right _ le),C,correct⟩

def traceConstant (u : UniversalFamily) : ℕ := 2^41 * (universalGap u + 1)

/-- One polynomial-time construction across both branches, with the
choice of branch computed from the same input word. -/
theorem UniversalFamily.traceRange (u : UniversalFamily) (size : PanelLinear B)
    (h : FieldTime x k) (card : ∀ i, Fintype.card (K i) = 4 ^ m i) (num : Numbering Bit)
    (ss : WordTime x (fun i => marks (s i))) (caps : WordTime x (fun i => marks (cap i)))
    (hs : ∀ i, 2 ≤ s i)
    (wide : ∀ i, traceConstant u * s i ≤ 2^m i) (low : ∀ i, traceConstant u * s i ≤ cap i)
    (high : ∀ i, traceConstant u * s i * (Nat.log 2 (s i) + 1) ≤ Fintype.card (K i) - cap i) :
    ∃ r : ∀ i, TraceSolution (K i) (s i) (cap i), TraceOrder x k num r ∧
      ∀ i, (r i).Small (max B u.linear) ∧ s i * (Nat.log 2 (s i) + 1) ≤ (r i).index.size ∧
        (r i).index.size ≤ 10240 * (s i * (Nat.log 2 (s i) + 1)) := by
  let p := fun i => 2^40 * s i * m i ≤ Fintype.card (K i) - cap i
  have bounds := fun i => trace_gap (universalGap_pos u) (hs i) (wide i) (low i)
    (show traceConstant u * s i * (Nat.log 2 (s i) + 1) ≤ 4^m i - cap i by
      rw [← card i]; exact high i)
  refine TraceOrder.pick (p := p) (h.size.traceGap card ss caps)
    (fun i r => r.Small (max B u.linear) ∧ s i * (Nat.log 2 (s i) + 1) ≤ r.index.size ∧
      r.index.size ≤ 10240 * (s i * (Nat.log 2 (s i) + 1))) ?_ ?_
  · let a : {i // p i} → I := Subtype.val
    obtain ⟨r,time,ok⟩ := (h.pull a (WordTime.self _)).traceOrder (fun i => card (a i))
      size num (ss.reindex a) (caps.reindex a) (fun i => hs (a i))
      (fun i => (bounds (a i)).1) (fun i => (bounds (a i)).2.1) (fun i => i.property)
    refine ⟨r,time,fun i => ⟨(ok i).1.mono (le_max_left _ _),?_⟩⟩
    rw [(ok i).2]
    exact ⟨switchCount_lower (hs _),switchCount_upper (hs _)⟩
  · let a : {i // ¬p i} → I := Subtype.val
    let sz : {i // ¬p i} → CircuitSize := fun i => ⟨s (a i),hs _⟩
    have room := fun i : {i // ¬p i} => (bounds (a i)).2.2.resolve_left
      (show ¬ 2^40 * s (a i) * m (a i) ≤ 4^m (a i) - cap (a i) by
        rw [← card]; exact i.property)
    obtain ⟨r,time,ok⟩ := u.directTrace (s := sz) (h.pull a (WordTime.self _))
      (fun i => card (a i)) num (ss.reindex a) (caps.reindex a)
      (fun i => (room i).1) (fun i => (room i).2.1)
      (fun i => by rw [card]; exact (room i).2.2)
    refine ⟨r,time,fun i => ⟨(ok i).1.mono (le_max_right _ _),?_⟩⟩
    rw [(ok i).2]
    exact ⟨programCount_lower (sz i),
      (u.count (sz i)).trans (Nat.mul_le_mul_right _ (by decide))⟩

#print axioms TraceSolution.Small.mono
#print axioms traceConstant
#print axioms UniversalFamily.traceRange

end Andreev.Bit
