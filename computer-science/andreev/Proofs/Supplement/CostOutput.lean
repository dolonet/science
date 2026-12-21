import CostBits
import CostFirst

namespace Andreev.Cuts

open Andreev.Bit Andreev.Network Andreev.Projection DG285.Membership.FieldInput

attribute [local instance] BuildInput.fieldFin

def ProjectionCost {I : Type} (s : I → WideInput) : Prop :=
  ∃ u : ∀ i, AdjoinRoot (s i).a.f × AdjoinRoot (s i).a.f → Factor ℝ (Fin (s i).a.n × Bool),
    (∀ i e, scalar (u i e) = 0 ∨ scalar (u i e) = 1) ∧
    (∀ i, imageNW (s i).cap (u i) = verifierSum (s i).a.c) ∧
    OrderTime (fun i => Q (s i).a.f) (fun i => (s i).raw)
      (fun i => projectionBits (s i).a.number (u i))

theorem fixed_output {I : Type} (s : I → WideInput) (can : ∀ i, (s i).Canonical)
    (hh : ∀ i, 2 ≤ (s i).a.f.natDegree)
    (bound : ∀ i, (48504000000 : ℝ) * (s i).a.s * Real.logb 2 (Q (s i).a.f) ≤
      fixedMargin (s i).a.p (s i).a.f.natDegree (s i).cap) : ProjectionCost s := by
  obtain ⟨w,time,_⟩ := fixed_single s can hh bound
  let z (i : I) := (s i).a.number
  let x (i : I) := (s i).raw
  have raw := WideInput.raw_time s can
  have field : SizeTime x z := BuildInput.field_time.size.pull (fun i => (s i).a) raw.left
  have num : SizeTime x (fun i => Numbering.fin (s i).a.n) :=
    (BuildInput.graphTime.pull (fun i => (s i).a) raw.left).inputs
  have out : GridOutputTime x z w :=
    ⟨TestTime.ofBools time.cells,time.addresses,fun b => time.lists b⟩
  obtain ⟨u,vals,proj,build⟩ := projection_time (fun i => (s i).a.c) out field num
  exact ⟨u,vals,proj,build.orderTime 21 (fun i => (s i).raw_length.trans (s i).word_length)⟩

theorem fixed_projection (p : ℕ) [Fact p.Prime] {k : ℕ → ℕ} {α : ℝ}
    (pos : 0 < α) (half : α ≤ 1/2)
    (law : PowerGap (fun i => p ^ Nat.clog p (i+3)) k α)
    (η : ℝ) (he : 0 < η) :
    ∃ S : ℕ, (∀ s : ℕ, ∃ h : ℕ, let T := ((s:ℝ)+2)^(1/α+η)
      T < ((p^h : ℕ) : ℝ) ∧ ((p^h : ℕ) : ℝ) ≤ p*T ∧ ∀ j : ℕ, j < h → ((p^j : ℕ) : ℝ) ≤ T) ∧
      ∀ {I : Type} (s : I → WideInput), (∀ i, (s i).Canonical) →
        (∀ i, (s i).a.p = p) → (∀ i, (s i).cap = k (Q (s i).a.f)) →
        (∀ i, S ≤ (s i).a.s) →
        (∀ i, (((s i).a.s:ℝ)+2)^(1/α+η) ≤ (Q (s i).a.f : ℝ)) → ProjectionCost s := by
  obtain ⟨S,hS⟩ := cost_margin p pos half law η he
  refine ⟨S,cost_first (Fact.out : p.Prime).two_le pos he,?_⟩
  intro I s can hp hc large size
  have eq (i : I) : Q (s i).a.f = p ^ (s i).a.f.natDegree := by
    change (s i).a.p ^ (s i).a.f.natDegree = _
    exact congrArg (fun r : ℕ => r ^ (s i).a.f.natDegree) (hp i)
  have ok (i : I) := hS _ (s i).a.f.natDegree (large i) (by rw [← eq]; exact size i)
  apply fixed_output s can (fun i => (ok i).1)
  intro i
  rw [hc i,eq i]
  exact (by simpa only [hp i] using (ok i).2)

#print axioms fixed_output
#print axioms fixed_projection

end Andreev.Cuts
