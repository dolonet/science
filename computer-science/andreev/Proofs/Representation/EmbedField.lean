import MappedEval
import ExtensionRoot
import MapPrime

namespace Andreev.Bit

open Polynomial DG285.Membership.FieldInput

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {p : I → ℕ} [∀ i, Fact (p i).Prime] {f : ∀ i, Polynomial (ZMod (p i))}
  [∀ i, Fact (Irreducible (f i))]
  {E : I → Type} [∀ i, Field (E i)] [∀ i, Fintype (E i)]
  [∀ i, CharP (E i) (p i)] {l : ∀ i, Numbering (E i)}

/-- Select a root in the numbered extension, then compute the embedding on
every residue class by evaluating its digit representative at this same root. -/
theorem FieldTime.embedSquare (h : FieldTime x l)
    (monic : ∀ i, (f i).Monic) (modulus : PolyCost x f)
    (base : WordTime x (fun i => marks (p i)))
    (degree : WordTime x (fun i => marks (f i).natDegree))
    (order : WordTime x (fun i => marks (Q (f i))))
    (square : ∀ i, Fintype.card (E i) = (Q (f i))^2) :
    ∃ ι : ∀ i, AdjoinRoot (f i) →+* E i,
      MapTime x (fun i => Numbering.ofEquiv (index (f i) (monic i))) l (fun i a => ι i a) := by
  let φ (i : I) := ZMod.castHom (dvd_refl (p i)) (E i)
  have he := h.primeMap base φ
  have count := degree.add (WordTime.fixed x (marks 1))
  let test (i : I) (a : E i) := (f i).eval₂ (φ i) a = 0
  have roots : ∀ i, ∃ a, test i a :=
    fun i => exists_extension_root (f i) (monic i) (E i) (φ i) (square i)
  have ht : TestTime x l test := by
    refine TestTime.build _ h.size ?_
    intro J B _ y s a env arg
    have coeff : PolyCost y (fun j => f (s j)) :=
      fun U {_} [_] {_} r idx old ih => modulus U (s ∘ r) idx (old.trans (env.reindex r)) ih
    have field := h.pull s env
    exact (coeff.mappedEval (env.trans (base.reindex s)) (env.trans (count.reindex s))
      (fun _ => Nat.lt_succ_self _) field (fun j => φ (s j)) (he.pull s env) arg).eq field.zero
  let a (i : I) := (l i).first (test i) (roots i)
  have arg : ValueTime x l a := ht.first h.size roots
  choose ι eval using fun i => root_embedding (f i) (monic i) (E i) (φ i) (a i)
    ((l i).first_spec (test i) (roots i))
  refine ⟨ι,MapTime.build _ order h.size ?_⟩
  intro J B _ y s v env hv
  let j (t : J) := (index (f (s t)) (monic (s t))).symm (v t)
  have src := env.trans (base.reindex s)
  have rep := PolyCost.digitRep j src (env.trans (degree.reindex s))
    (env.trans (order.reindex s)) hv
  have values := rep.mappedEval src (env.trans (count.reindex s))
    (fun t => digitRep_bound (j t)) (h.pull s env) (fun t => φ (s t))
    (he.pull s env) (arg.pull s env)
  refine values.congr (fun _ => rfl) ?_
  intro t
  dsimp only
  rw [← eval (s t) (j t)]
  simp only [j,Equiv.apply_symm_apply]

#print axioms FieldTime.embedSquare

end Andreev.Bit
