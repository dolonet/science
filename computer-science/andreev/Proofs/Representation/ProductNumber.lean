import ValueTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A]
  {V W : I → Type} {x : I → List A}
  {e : ∀ i, Numbering (V i)} {f : ∀ i, Numbering (W i)}
  {a : ∀ i, V i} {b : ∀ i, W i} {p : ∀ i, V i × W i}

theorem SizeTime.prod (he : SizeTime x e) (hf : SizeTime x f) :
    SizeTime x (fun i => (e i).prod (f i)) :=
  WordTime.mul he hf

theorem ValueTime.pair (ha : ValueTime x e a) (hb : ValueTime x f b)
    (width : SizeTime x f) :
    ValueTime x (fun i => (e i).prod (f i)) (fun i => (a i,b i)) :=
  WordTime.add hb (WordTime.mul width ha)

theorem ValueTime.fst (h : ValueTime x (fun i => (e i).prod (f i)) p)
    (width : SizeTime x f) : ValueTime x e (fun i => (p i).1) := by
  refine (WordTime.div h width).congr (fun _ => rfl) ?_
  intro i
  have he := finProdFinEquiv.symm_apply_apply
    ((e i).rank (p i).1,(f i).rank (p i).2)
  exact congrArg (fun z => marks z.1.val) he

theorem ValueTime.snd (h : ValueTime x (fun i => (e i).prod (f i)) p)
    (width : SizeTime x f) : ValueTime x f (fun i => (p i).2) := by
  refine (WordTime.mod h width).congr (fun _ => rfl) ?_
  intro i
  have he := finProdFinEquiv.symm_apply_apply
    ((e i).rank (p i).1,(f i).rank (p i).2)
  exact congrArg (fun z => marks z.2.val) he

#print axioms SizeTime.prod
#print axioms ValueTime.pair
#print axioms ValueTime.fst
#print axioms ValueTime.snd

end Andreev.Bit
