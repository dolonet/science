import Grid.RouterTransfer
namespace Grid.Routing
open Grid Grid.Routing Grid.Complexity Grid.Complexity.Projection
open Grid.Routing.Expr
variable {P Q : Problem} {A : Layout P} {B : Layout Q} {f : Copy P Q} {p : Program}

-- Independent check at arbitrary flat addresses, including validity of fetches.
theorem safe_addresses (h : Realizes A B f p) (s : Shape) (x : P.Data s) (raw : ℕ → Bool)
    (hx : ∀ i, raw (A.address s i) = P.bits s x i) :
    (Q.yes _ (f.reduction.map s x) ↔ P.yes s x) ∧
    ∀ z, z < eval (env P s 0) p.length →
      eval (env P s z) p.bit < 2 + volume P s ∧
      ∃ j, (B.address _ j = z ∧ output p.bit (env P s z) raw =
        Q.bits _ (f.reduction.map s x) j) := by
  refine ⟨(Routing.correct h s x raw hx).1,fun z hz => ?_⟩
  rw [(h s).2.1] at hz
  have hm := Finset.mem_range.mpr hz
  rw [← B.exactRange] at hm
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hm
  refine ⟨?_,j,rfl,(Routing.correct h s x raw hx).2 j⟩
  rw [(h s).2.2]
  cases f.route s j with
  | inl b =>
    have := flag_lt b
    change flag b < _
    omega
  | inr i =>
    have hm := Finset.mem_image_of_mem (A.address s) (Finset.mem_univ i)
    rw [A.exactRange,Finset.mem_range] at hm
    exact Nat.add_lt_add_left hm _

theorem gadget_runtime (s : Shape) (m : Option Mode) :
    gadget.runtime unsat s ≤ gadget.bound * (80 * span unsat s ^ 2) :=
  (time_le (uniform14 m) s).trans (Nat.mul_le_mul_left _ (gadget_bound m s))

theorem guard_runtime (s : Shape) (full : Bool) :
    guard.runtime minimum s ≤ guard.bound * (4 * span minimum s) :=
  (time_le (uniform15 full) s).trans (Nat.mul_le_mul_left _ (table_bound full s))


/-- The reduction model extends base computations by finite sequences
of fixed block programs. The layout at each boundary must agree. -/
inductive Chain (R : Realization) {P : Problem} :
    ∀ {S : Problem}, Reduction P S → Layout S → (∀ s, task P s) → Prop
  | source {S : Problem} (u : Reduction P S) (L : Layout S) (t : ∀ s, task P s)
      (h : R u L t) : Chain @R u L t
  | next {Q S : Problem} {u : Reduction P Q} {A : Layout Q} {B : Layout S}
      {t : ∀ s, task P s} {f : Copy Q S} {p : Program}
      (hu : Chain @R u A t) (hf : Realizes A B f p) :
      Chain @R (u.thenMap f.reduction) B (appendTime u t p)

abbrev chained (R : Realization) : Realization :=
  fun {_ _} f A t => Chain @R f A t

theorem chain_start {R : Realization} {K : Problem → Prop} (hq : Hard R K A) :
    Hard (chained R) K A := by
  intro S hs
  obtain ⟨u,t,hu,ht⟩ := hq S hs
  exact ⟨u,t,Chain.source u A t hu,ht⟩

theorem chain_transfer {R : Realization} {K : Problem → Prop} (h : Realizes A B f p)
    (hq : Hard (chained R) K A) : Hard (chained R) K B := by
  intro S hs
  obtain ⟨u,t,hu,ht⟩ := hq S hs
  exact ⟨_,_,Chain.next hu h,append_polynomial h u t ht⟩

theorem theorem16_hardness {R : Realization} {K : Problem → Prop}
    (base : Hard (chained R) K clauseInput) (mode : Option Mode) :
    Hard (chained R) K (clauseOutput mode) :=
  chain_transfer (uniform14 mode) base

theorem proposition17_hardness {R : Realization} {K : Problem → Prop}
    (base : Hard (chained R) K tableInput) (full : Bool) :
    Hard (chained R) K (tableOutput full) :=
  chain_transfer (uniform15 full) base

end Grid.Routing
