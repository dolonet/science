import Consequences

/-! The projection takes a locally readable representation as input.
Construction of a representation over prime fields remains a premise. -/

namespace DG29.NW
open DG285 DG285.Grid DG285.Plane DG285.HCProjection Andreev.Projection
open scoped Classical
noncomputable section

/-- The lists partition the marked symbols at each addressed row. -/
structure LabeledLists {K I : Type} (address : I ↪ K) (marked : K → K → Prop) where
  symbols : I → Bool → Finset K
  partition : ∀ i y, marked (address i) y ↔ y ∈ symbols i false ∨ y ∈ symbols i true
  disjoint : ∀ i, Disjoint (symbols i false) (symbols i true)

namespace LabeledLists

variable {K I Word : Type}
    {address : I ↪ K} {table : Table K K Word}

def read (lists : LabeledLists address table.marked) (i : I) (y : K) : Bool :=
  if y ∈ lists.symbols i true then true else false

theorem read_of_mem (lists : LabeledLists address table.marked)
    {i : I} {y : K} {b : Bool} (h : y ∈ lists.symbols i b) :
    lists.read i y = b := by
  cases b
  · have hn : y ∉ lists.symbols i true := fun ht => Finset.disjoint_left.mp (lists.disjoint i) h ht
    simp [read, hn]
  · simp [read, h]

/-- Orient the promised equivalence from fits to inputs, then read the
input bits using the supplied lists. -/
def toRepresentation (lists : LabeledLists address table.marked)
    (accepts : (I → Bool) → Prop)
    (e : {word // table.Contains word} ≃ {bits // accepts bits})
    (localReads : ∀ word : {word // table.Contains word}, ∀ i,
      table.value word.val (address i) ∈ lists.symbols i ((e word).val i)) :
    Representation K K Word I Bool where
  toTable := table
  address := address
  read := lists.read
  accepts := accepts
  equiv := e
  read_eq word i := lists.read_of_mem (localReads word i)

/-- The marked cells of any finite Boolean representation give disjoint
labeled lists by filtering each row on its readout. -/
def ofRepresentation [Fintype K] (rep : Representation K K Word I Bool) :
    LabeledLists rep.address rep.marked where
  symbols i b := Finset.univ.filter fun y => rep.marked (rep.address i) y ∧ rep.read i y = b
  partition i y := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases rep.read i y <;> simp
  disjoint i := by
    apply Finset.disjoint_left.mpr
    intro y hfalse htrue
    have hf := ((Finset.mem_filter.mp hfalse).2).2
    have ht := ((Finset.mem_filter.mp htrue).2).2
    exact Bool.false_ne_true (hf.symm.trans ht)

end LabeledLists

variable {K V R : Type} [Field K] [Fintype K] [Fintype V] [DecidableEq V]
  [Field R] {k n s : ℕ}

private def arcRep (c : Circuit n s) (rep : Representation K K (BoundedPolynomial K k) (Fin n) Bool)
    (onBits : rep.accepts = accepted c) (e : Arc V ≃ Fin n) :
    Representation K K (BoundedPolynomial K k) (Arc V) Bool where
  toTable := rep.toTable
  address := e.toEmbedding.trans rep.address
  read := rep.read ∘ e
  accepts x := accepted c (x ∘ e.symm)
  equiv := rep.equiv.trans (Equiv.subtypeEquiv (Equiv.arrowCongr e.symm (Equiv.refl Bool))
    (by
      intro x
      change rep.accepts x ↔ accepted c ((x ∘ e) ∘ e.symm)
      rw [onBits]
      simp only [Function.comp_def,Equiv.apply_symm_apply]))
  read_eq p i := rep.read_eq p (e i)

theorem projection_of_readable_representation (c : Circuit n s) (root : V) (e : Arc V ≃ Fin n)
    (hc : ∀ bits, accepted c (bits ∘ e.symm) ↔ Hamiltonian root (fromIncidence bits))
    (rep : Representation K K (BoundedPolynomial K k) (Fin n) Bool)
    (onBits : rep.accepts = accepted c)
    (onPoly : ∀ p x, rep.value p x = p.val.eval x) :
    IsProjection (nisanWigderson K R k) (hamiltonianPolynomial root R) := by
  let a := arcRep c rep onBits e
  refine ⟨_,?_,nisanWigderson_projection_hamiltonian root a onPoly hc⟩
  rintro ⟨x,y⟩
  dsimp only
  by_cases hm : a.marked x y
  · by_cases hi : ∃ i, a.address i = x
    · obtain ⟨i,rfl⟩ := hi
      rw [a.cellWeight_marked_address _ i hm]
      unfold arcWeight
      split
      · exact Or.inr ⟨i,rfl⟩
      · exact Or.inl ⟨1,by simp⟩
    · rw [a.cellWeight_marked_other _ hm hi]
      exact Or.inl ⟨1,by simp⟩
  · rw [a.cellWeight_unmarked _ hm]
    exact Or.inl ⟨0,by simp⟩

/-- A polynomial threshold for the representation premise, indexed by
successive primes starting at three. -/
def PrimeReadableRepresentation (k : ℕ → ℕ) : Prop :=
  ∃ A d : ℕ, ∀ {s n : ℕ} (c : Circuit n s) (j : ℕ),
    A * (s + 1)^d ≤ primeAt j →
      ∃ rep : Representation (primeIndex j) (primeIndex j)
          (BoundedPolynomial (primeIndex j) (k (primeAt j))) (Fin n) Bool,
        rep.accepts = accepted c ∧ ∀ p x, rep.value p x = p.val.eval x

/-- The representation premise stated directly in terms of actual
polynomial evaluations and disjoint labeled lists. -/
structure CircuitListWitness (K : Type) [Field K] {n s : ℕ} (c : Circuit n s) (k : ℕ) where
  marked : K → K → Prop
  address : Fin n ↪ K
  lists : LabeledLists address marked
  equiv : {p : BoundedPolynomial K k // ∀ x, marked x (p.val.eval x)} ≃
    {bits // accepted c bits}
  reads : ∀ p : {p : BoundedPolynomial K k // ∀ x, marked x (p.val.eval x)}, ∀ i,
    p.val.val.eval (address i) ∈ lists.symbols i ((equiv p).val i)

def CircuitListWitness.toRepresentation (c : Circuit n s) (w : CircuitListWitness K c k) :
    Representation K K (BoundedPolynomial K k) (Fin n) Bool :=
  w.lists.toRepresentation (table := ⟨fun p x => p.val.eval x, w.marked⟩)
    (accepted c) w.equiv w.reads

def CircuitListWitness.ofRepresentation (c : Circuit n s)
    (rep : Representation K K (BoundedPolynomial K k) (Fin n) Bool)
    (onBits : rep.accepts = accepted c)
    (onPoly : ∀ p x, rep.value p x = p.val.eval x) : CircuitListWitness K c k := by
  let fits : {p : BoundedPolynomial K k // ∀ x, rep.marked x (p.val.eval x)} ≃
      {p // rep.toTable.Contains p} :=
    Equiv.subtypeEquiv (Equiv.refl _) (by
      intro p
      change (∀ x, rep.marked x (p.val.eval x)) ↔ ∀ x, rep.marked x (rep.value p x)
      simp only [onPoly])
  let inputs : {bits // rep.accepts bits} ≃ {bits // accepted c bits} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun bits =>
      Iff.of_eq (congrFun onBits bits))
  refine ⟨rep.marked, rep.address, LabeledLists.ofRepresentation rep,
    fits.trans (rep.equiv.trans inputs), ?_⟩
  intro p i
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, p.property _, ?_⟩
  change rep.read i (p.val.val.eval (rep.address i)) = (rep.equiv (fits p)).val i
  rw [← onPoly]
  exact rep.read_eq (fits p) i

def PrimeListRepresentation (k : ℕ → ℕ) : Prop :=
  ∃ A d : ℕ, ∀ {s n : ℕ} (c : Circuit n s) (j : ℕ),
    A * (s + 1)^d ≤ primeAt j →
      Nonempty (CircuitListWitness (primeIndex j) c (k (primeAt j)))

theorem prime_readable_of_lists {k : ℕ → ℕ} (h : PrimeListRepresentation k) :
    PrimeReadableRepresentation k := by
  obtain ⟨A, d, hA⟩ := h
  refine ⟨A, d, ?_⟩
  intro s n c j hj
  obtain ⟨w⟩ := hA c j hj
  exact ⟨w.toRepresentation c, rfl, fun _ _ => rfl⟩

theorem prime_lists_iff_readable {k : ℕ → ℕ} :
    PrimeListRepresentation k ↔ PrimeReadableRepresentation k := by
  refine ⟨prime_readable_of_lists, ?_⟩
  rintro ⟨A, d, hA⟩
  refine ⟨A, d, ?_⟩
  intro s n c j hj
  obtain ⟨rep, onBits, onPoly⟩ := hA c j hj
  exact ⟨CircuitListWitness.ofRepresentation c rep onBits onPoly⟩

theorem prime_readable_of_exact {k : ℕ → ℕ} (h : PrimeRepresentation k) :
    PrimeReadableRepresentation k := by
  obtain ⟨A, d, hA⟩ := h
  refine ⟨A, d, ?_⟩
  intro s n c j hj
  obtain ⟨_, r, _⟩ := hA c j hj
  exact ⟨r.rep, r.onBits, r.onPoly⟩

theorem prime_HC_of_readable_representation (R : Type) [Field R] {k : ℕ → ℕ}
    (h : PrimeReadableRepresentation k) : PProjection (PrimeNW R k) (HC R) := by
  obtain ⟨A,d,hA⟩ := h
  refine ⟨A*513^d,3*d,?_⟩
  intro i
  obtain ⟨s,c,hs,hc⟩ := verifier_size i
  let j := A*(s+1)^d
  have hj : j+1 ≤ primeAt j := Nat.le_nth (fun hf =>
    False.elim (Nat.infinite_setOf_prime hf))
  obtain ⟨rep, onBits, onPoly⟩ := hA c j (Nat.le_of_succ_le hj)
  refine ⟨j, ?_, projection_of_readable_representation c (0 : Vert i)
    finProdFinEquiv hc rep onBits onPoly⟩
  have h1 : s+1 ≤ 513*(i+1)^3 := by
    have := Nat.one_le_pow 3 (i+1) (by omega)
    omega
  rw [pow_mul,mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)

/-- Membership holds unconditionally. The projection takes the prime-field
representation at the Johnson cutoff as its premise. -/
theorem prime_readable_at_johnson (R : Type) [Field R] :
    FormulaVNP R (fun j => primeIndex j × primeIndex j) (PrimeNW R johnson) ∧
    (PrimeReadableRepresentation johnson → PProjection (PrimeNW R johnson) (HC R)) :=
  ⟨prime_cutoff_membership R, prime_HC_of_readable_representation R⟩

theorem prime_lists_at_johnson (R : Type) [Field R] :
    FormulaVNP R (fun j => primeIndex j × primeIndex j) (PrimeNW R johnson) ∧
    (PrimeListRepresentation johnson → PProjection (PrimeNW R johnson) (HC R)) :=
  ⟨prime_cutoff_membership R, fun h =>
    prime_HC_of_readable_representation R (prime_readable_of_lists h)⟩

#print axioms prime_lists_iff_readable
#print axioms prime_readable_of_lists
#print axioms prime_lists_at_johnson
#print axioms LabeledLists.toRepresentation
#print axioms LabeledLists.ofRepresentation
#print axioms projection_of_readable_representation
#print axioms prime_readable_of_exact
#print axioms prime_HC_of_readable_representation
#print axioms prime_readable_at_johnson

end
end DG29.NW
