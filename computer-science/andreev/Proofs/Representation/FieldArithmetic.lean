import FieldFold
import FieldInverse

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A} {n : I → ℕ}
  {K : I → Type} [∀ i, Field (K i)] {f : ∀ i, Numbering (K i)}

theorem FieldTime.pow (h : FieldTime x f) {a : ∀ i, K i}
    (ha : ValueTime x f a) (hn : WordTime x (fun i => marks (n i))) :
    ValueTime x f (fun i => a i ^ n i) :=
  h.powOfOne h.one hn ha

theorem FieldTime.sumFin (h : FieldTime x f)
    (hn : WordTime x (fun i => marks (n i))) (a : ∀ i, Fin (n i) → K i)
    (ha : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (j : ∀ t, Fin (n (s t))),
      WordTime y (fun t => x (s t)) →
      WordTime y (fun t => marks (j t).val) →
      ValueTime y (fun t => f (s t)) (fun t => a (s t) (j t))) :
    ValueTime x f (fun i => ∑ j : Fin (n i), a i j) :=
  h.sumFinOfZero h.zero hn a ha

theorem FieldTime.prodFin (h : FieldTime x f)
    (hn : WordTime x (fun i => marks (n i))) (a : ∀ i, Fin (n i) → K i)
    (ha : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (j : ∀ t, Fin (n (s t))),
      WordTime y (fun t => x (s t)) →
      WordTime y (fun t => marks (j t).val) →
      ValueTime y (fun t => f (s t)) (fun t => a (s t) (j t))) :
    ValueTime x f (fun i => ∏ j : Fin (n i), a i j) := by
  let term (i : I) (r : ℕ) := if hr : r < n i then a i ⟨r, hr⟩ else 1
  let prefixProd (i : I) (r : ℕ) := (Finset.range r).prod (term i)
  have h0 : ValueTime x f (fun i => prefixProd i 0) :=
    h.one.congr (fun _ => rfl) (fun i => by simp [prefixProd, ValueTime])
  refine (ValueTime.fold h.size hn prefixProd h0 ?_).congr (fun _ => rfl) ?_
  · intro J B _ y s j env idx acc
    refine ((h.pull s env).mul acc (ha J s j env idx)).congr (fun _ => rfl) ?_
    intro t
    change marks ((f (s t)).rank (prefixProd (s t) (j t).val * a (s t) (j t))).val =
      marks ((f (s t)).rank (prefixProd (s t) ((j t).val + 1))).val
    rw [show prefixProd (s t) ((j t).val + 1) =
      prefixProd (s t) (j t).val * term (s t) (j t).val from Finset.prod_range_succ _ _]
    cases j t with
    | mk r hr => simp [term, hr]
  · intro i
    change marks ((f i).rank (prefixProd i (n i))).val =
      marks ((f i).rank (∏ j : Fin (n i), a i j)).val
    rw [Finset.prod_fin_eq_prod_range]

variable {V : I → Type} [∀ i, Fintype (V i)] {e : ∀ i, Numbering (V i)}

theorem FieldTime.sum (h : FieldTime x f) (sz : SizeTime x e)
    (a : ∀ i, V i → K i)
    (ha : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (v : ∀ t, V (s t)), WordTime y (fun t => x (s t)) →
      ValueTime y (fun t => e (s t)) v →
      ValueTime y (fun t => f (s t)) (fun t => a (s t) (v t))) :
    ValueTime x f (fun i => ∑ j, a i j) := by
  refine (h.sumFin sz (fun i j => a i ((e i).elem j)) ?_).congr (fun _ => rfl) ?_
  · intro J B _ y s j env idx
    refine ha J s (fun t => (e (s t)).elem (j t)) env ?_
    exact idx.congr (fun _ => rfl) (fun t => by simp [Numbering.rank])
  · intro i
    exact congrArg (fun z => marks ((f i).rank z).val) ((e i).elem.sum_comp (a i))

theorem FieldTime.prod (h : FieldTime x f) (sz : SizeTime x e)
    (a : ∀ i, V i → K i)
    (ha : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (v : ∀ t, V (s t)), WordTime y (fun t => x (s t)) →
      ValueTime y (fun t => e (s t)) v →
      ValueTime y (fun t => f (s t)) (fun t => a (s t) (v t))) :
    ValueTime x f (fun i => ∏ j, a i j) := by
  refine (h.prodFin sz (fun i j => a i ((e i).elem j)) ?_).congr (fun _ => rfl) ?_
  · intro J B _ y s j env idx
    refine ha J s (fun t => (e (s t)).elem (j t)) env ?_
    exact idx.congr (fun _ => rfl) (fun t => by simp [Numbering.rank])
  · intro i
    exact congrArg (fun z => marks ((f i).rank z).val) ((e i).elem.prod_comp (a i))

theorem FieldTime.dot (h : FieldTime x f) (sz : SizeTime x e)
    {a b : ∀ i, V i → K i} (ha : MapTime x e f a) (hb : MapTime x e f b) :
    ValueTime x f (fun i => Matrix.dotProduct (a i) (b i)) := by
  refine h.sum sz (fun i j => a i j * b i j) ?_
  intro J B _ y s v env arg
  have t := h.pull s env
  exact t.mul ((ha.pull s env).apply t.size arg) ((hb.pull s env).apply t.size arg)

#print axioms FieldTime.pow
#print axioms FieldTime.sumFin
#print axioms FieldTime.prodFin
#print axioms FieldTime.sum
#print axioms FieldTime.prod
#print axioms FieldTime.dot

end Andreev.Bit
