import ProductNumber

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A]
  {V W : I → Type} {x : I → List A}
  {e : ∀ i, Numbering (V i)} {f : ∀ i, Numbering (W i)}

theorem MapTime.build (g : ∀ i, V i → W i) (domain : SizeTime x e) (codomain : SizeTime x f)
    (entry : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B} (s : J → I)
      (v : ∀ j, V (s j)), WordTime y (fun j => x (s j)) →
      ValueTime y (fun j => e (s j)) v →
      ValueTime y (fun j => f (s j)) (fun j => g (s j) (v j))) :
    MapTime x e f g := by
  let J := (i : I) × Fin (e i).size
  let env (j : J) := x j.1
  let idx (j : J) := marks j.2.val
  let arg (j : J) := (e j.1).elem j.2
  refine WordTime.arrayBuild _ domain codomain ?_
  refine entry J Sigma.fst arg (WordTime.fst env idx) ?_
  refine (WordTime.snd env idx).congr (fun _ => rfl) ?_
  intro j
  simp [arg,idx,Numbering.rank]

theorem TestTime.build (p : ∀ i, V i → Prop) (domain : SizeTime x e)
    (entry : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B} (s : J → I)
      (v : ∀ j, V (s j)), WordTime y (fun j => x (s j)) →
      ValueTime y (fun j => e (s j)) v →
      WordTime y (fun j => [truthBit (p (s j) (v j))])) :
    TestTime x e p := by
  let J := (i : I) × Fin (e i).size
  let env (j : J) := x j.1
  let idx (j : J) := marks j.2.val
  let arg (j : J) := (e j.1).elem j.2
  refine WordTime.tabulate _ domain ?_
  refine entry J Sigma.fst arg (WordTime.fst env idx) ?_
  refine (WordTime.snd env idx).congr (fun _ => rfl) ?_
  intro j
  simp [arg,idx,Numbering.rank]

theorem MapTime.comp {U : I → Type} {d : ∀ i, Numbering (U i)}
    {g : ∀ i, V i → W i} {h : ∀ i, W i → U i} (outer : MapTime x f d h)
    (inner : MapTime x e f g) (src : SizeTime x e) (mid : SizeTime x f)
    (tgt : SizeTime x d) : MapTime x e d (fun i => h i ∘ g i) := by
  refine MapTime.build _ src tgt ?_
  intro J B _ y s v env arg
  exact (outer.pull s env).apply (tgt.pull s env)
    ((inner.pull s env).apply (mid.pull s env) arg)

#print axioms MapTime.build
#print axioms TestTime.build
#print axioms MapTime.comp

end Andreev.Bit
