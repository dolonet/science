import Grid.RouterRuntime

/-! Composition in the block model. A preceding computation is specified
by its output on valid instances, its layout, and a time bound. The
additional stage is a single fixed program on this same layout. -/
namespace Grid.Routing
open Grid.Complexity Grid.Complexity.Projection Expr

variable {P Q S : Problem}
def task (P : Problem) (s : Shape) := P.Data s → ℕ
abbrev Realization := ∀ {P Q : Problem}, Reduction P Q → Layout Q →
  (∀ s, task P s) → Prop

def PolyTime (P : Problem) (t : ∀ s, task P s) :=
  ∃ c k : ℕ, ∀ s x, t s x ≤ c * span P s ^ k

def appendTime (u : Reduction P Q) (t : ∀ s, task P s) (p : Program) :
    ∀ s, task P s := fun s x => t s x + p.runtime Q (u.shape s)

theorem append_polynomial {A : Layout Q} {B : Layout S} {f : Copy Q S} {p : Program}
    (h : Realizes A B f p) (u : Reduction P Q) (t : ∀ s, task P s)
    (ht : PolyTime P t) : PolyTime P (appendTime u t p) := by
  obtain ⟨a,i,ha⟩ := ht
  obtain ⟨b,j,hb⟩ := growth_comp u.shape u.bounded (runtime h)
  refine ⟨a+b,max i j,fun s x => ?_⟩
  have hp : 0 < span P s := by unfold span; omega
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((ha s x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (le_max_left ..))))
    ((hb s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (le_max_right ..))))

/-- A base computation followed by a fixed arithmetic program. The
constructors demand agreement of the two array layouts. -/
inductive Follow (R : Realization) {P S : Problem} :
    Reduction P S → Layout S → (∀ s, task P s) → Prop
  | run {Q : Problem} (u : Reduction P Q) (A : Layout Q) (B : Layout S)
      (t : ∀ s, task P s) (hu : R u A t) (f : Copy Q S) (p : Program)
      (hf : Realizes A B f p) : Follow R (u.thenMap f.reduction) B (appendTime u t p)

def Hard (R : Realization) (K : Problem → Prop) {Q : Problem} (A : Layout Q) :=
  ∀ P, K P → ∃ (u : Reduction P Q) (t : ∀ s, task P s), R u A t ∧ PolyTime P t

theorem transfer {R : Realization} {K : Problem → Prop} {A : Layout Q} {B : Layout S}
    {f : Copy Q S} {p : Program} (h : Realizes A B f p) (hQ : Hard R K A) :
    Hard (@Follow R) K B := by
  intro P hP
  obtain ⟨u,t,hu,ht⟩ := hQ P hP
  exact ⟨_,_,.run u A B t hu f p h,append_polynomial h u t ht⟩

def clauseInput : Layout unsat := block _
def clauseOutput (mode : Option Mode) : Layout (membership mode) := block _
def tableInput : Layout minimum := truth _
def tableOutput (full : Bool) : Layout (budget full) := truth _

theorem hardness14 {R : Realization} {K : Problem → Prop}
    (base : Hard R K clauseInput) (mode : Option Mode) :
    Hard (@Follow R) K (clauseOutput mode) :=
  transfer (uniform14 mode) base

theorem hardness15 {R : Realization} {K : Problem → Prop}
    (base : Hard R K tableInput) (full : Bool) :
    Hard (@Follow R) K (tableOutput full) :=
  transfer (uniform15 full) base

end Grid.Routing
