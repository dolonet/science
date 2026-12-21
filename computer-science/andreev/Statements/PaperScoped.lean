import BuilderTransfer
import CapExtension
import ScopeCap

namespace Andreev.Paper

open Andreev.Bit Andreev.Network DG285.Plane

/-- The cap machine for prime orders is promised to work on those orders.
The eventual interval constrains only the primes. -/
def PrimeCaps : Prop :=
  ∀ (nz : Bool) (k : ℕ → ℕ),
    WordTime (fun q : {q : ℕ // q.Prime} => marks q.val) (fun q => marks (k q.val)) →
    (∀ q : ℕ, q.Prime → k q < q) →
    ∀ B : ℕ, (∀ q : ℕ, q.Prime → B ≤ q → johnson q ≤ k q ∧ k q ≤ q / 3) →
      DecisionComplete (matrixExists .primes nz k) ∧ CountingComplete (matrixCount .primes nz k)

/-- The cap machine for powers of one fixed prime is promised to work
on the positive powers of that prime, with the exponent absent from its input. -/
def PowerCaps : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ (nz : Bool) (k : ℕ → ℕ),
      WordTime (fun a : {a : ℕ // 0 < a} => marks (p ^ a.val))
        (fun a => marks (k (p ^ a.val))) →
      (∀ a : ℕ, 0 < a → k (p ^ a) < p ^ a) →
      ∀ B : ℕ, (∀ a : ℕ, 0 < a → B ≤ p ^ a →
        johnson (p ^ a) ≤ k (p ^ a) ∧ k (p ^ a) ≤ p ^ a / 3) →
        DecisionComplete (matrixExists (.powers p) nz k) ∧
          CountingComplete (matrixCount (.powers p) nz k)

/-- Below the threshold keep any legal degree cap. Beyond it use the
closed Johnson interval, which is nonempty at every field order. -/
private def normalizedCap (B : ℕ) (k : ℕ → ℕ) (q : ℕ) : ℕ :=
  if q < B then min (k q) (q - 1) else min (max (johnson q) (k q)) (q / 3)

private theorem normalizedCap_time (B : ℕ) {k : ℕ → ℕ}
    (cap : WordTime marks (fun q => marks (k q))) :
    WordTime marks (fun q => marks (normalizedCap B k q)) := by
  have input := WordTime.self marks
  have below := input.lt (WordTime.fixed marks (marks B))
  have early := cap.min (input.sub (WordTime.fixed marks (marks 1)))
  have large : WordTime marks (fun q => marks (max (johnson q) (k q))) := by
    refine ((johnson_time.le cap).cond cap johnson_time).congr (fun _ => rfl) ?_
    intro q
    by_cases h : johnson q ≤ k q
    · simp [h, max_eq_right h]
    · have h' := (lt_of_not_ge h).le
      simp [h, max_eq_left h']
  have late := large.min (input.div (WordTime.fixed marks (marks 3)))
  refine (below.cond early late).congr (fun _ => rfl) ?_
  intro q
  by_cases h : q < B <;> simp [normalizedCap, h]

private theorem normalizedCap_lt (B : ℕ) (k : ℕ → ℕ) (q : ℕ) (hq : 1 < q) :
    normalizedCap B k q < q := by
  unfold normalizedCap
  split
  · have hb := min_le_right (k q) (q - 1)
    omega
  · have hb := min_le_right (max (johnson q) (k q)) (q / 3)
    omega

private theorem normalizedCap_range (B : ℕ) (k : ℕ → ℕ) (q : ℕ) (hq : max B 2 ≤ q) :
    johnson q ≤ normalizedCap B k q ∧ normalizedCap B k q ≤ q / 3 := by
  rw [normalizedCap, if_neg (not_lt_of_ge ((le_max_left B 2).trans hq))]
  refine ⟨le_min (le_max_left _ _) (johnson_range q ((le_max_right B 2).trans hq)).2,
    min_le_right _ _⟩

private theorem normalizedCap_agrees (B : ℕ) (k : ℕ → ℕ) (q : ℕ) (h : k q < q)
    (tail : B ≤ q → johnson q ≤ k q ∧ k q ≤ q / 3) : k q = normalizedCap B k q := by
  rw [normalizedCap]
  by_cases hB : q < B
  · rw [if_pos hB, min_eq_left (show k q ≤ q - 1 by omega)]
  · obtain ⟨lo, hi⟩ := tail (le_of_not_gt hB)
    rw [if_neg hB, max_eq_right lo, min_eq_left hi]

private theorem normalizedTransfer {w : Construction} (h : BuildTime w)
    (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime) (nz : Bool)
    {k l : ℕ → ℕ} (B : ℕ) (cap : WordTime marks (fun q => marks (l q)))
    (same : matrixWitness u nz k = matrixWitness u nz (normalizedCap B l)) :
    DecisionComplete (matrixExists u nz k) ∧ CountingComplete (matrixCount u nz k) := by
  have complete := h.transfer u hu nz (normalizedCap_time B cap) (normalizedCap_lt B l)
    (max B 2) (normalizedCap_range B l)
  have he : matrixExists u nz k = matrixExists u nz (normalizedCap B l) :=
    congrArg (fun r : List Bool → List Bool → Prop => fun x => ∃ a, r x a) same
  have hc : matrixCount u nz k = matrixCount u nz (normalizedCap B l) :=
    congrArg (fun r : List Bool → List Bool → Prop => fun x => Nat.card {a // r x a}) same
  rw [he, hc]
  exact complete

/-- Extend the timed cap, normalize its range globally, then use equality
of the witness predicate at every allowed order, including the finite prefix. -/
theorem scoped_caps {w : Construction} (h : BuildTime w) : PrimeCaps ∧ PowerCaps := by
  constructor
  · intro nz k cap legal B tail
    obtain ⟨l, hl, same⟩ := primes_extension cap
    refine normalizedTransfer h .primes (fun p e => by cases e) nz B hl (cap_at_primes nz ?_)
    intro q hq
    have eq := same q hq
    refine eq.trans (normalizedCap_agrees B l q (eq ▸ legal q hq) ?_)
    intro hB
    rw [← eq]
    exact tail q hq hB
  · intro p hp nz k cap legal B tail
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨l, hl, same⟩ := powers_extension p cap
    refine normalizedTransfer h (.powers p) (fun q e => by cases e; exact hp) nz B hl
      (cap_at_powers p nz ?_)
    intro a ha
    have eq := same a ha
    refine eq.trans (normalizedCap_agrees B l (p ^ a) (eq ▸ legal a ha) ?_)
    intro hB
    rw [← eq]
    exact tail a ha hB

#print axioms PrimeCaps
#print axioms PowerCaps
#print axioms scoped_caps

end Andreev.Paper
