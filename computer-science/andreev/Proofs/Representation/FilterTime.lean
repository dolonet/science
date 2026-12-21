import SubtypeNumber
import TruthTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V W : I → Type} {e : ∀ i, Numbering (V i)} {f : ∀ i, Numbering (W i)}
  {p : ∀ i, V i → Prop} {v : ∀ i, {v // p i v}}

theorem TestTime.sizeSubtype (t : TestTime x e p) (sz : SizeTime x e) :
    SizeTime x (fun i => (e i).subtype (p i)) := by
  let J := (i : I) × Fin (e i).size
  let env (j : J) := x j.1
  let pos (j : J) := marks j.2.val
  unfold SizeTime
  simp only [Numbering.subtype_size]
  refine WordTime.sumFin _ sz ?_
  exact (WordTime.ofFn (fun j : J => fun k => truthBit (p j.1 ((e j.1).elem k)))
    (fun j => j.2) (t.pull Sigma.fst (WordTime.fst env pos)) (WordTime.snd env pos)).truthCount

theorem TestTime.before (t : TestTime x e p) (sz : SizeTime x e) {n : I → ℕ}
    (hn : WordTime x (fun i => marks (n i))) :
    WordTime x (fun i => marks (∑ j : Fin (e i).size,
      (if truthBit (p i ((e i).elem j) ∧ j.val < n i) then 1 else 0 : ℕ))) := by
  let J := (i : I) × Fin (e i).size
  let env (j : J) := x j.1
  let pos (j : J) := marks j.2.val
  have old := WordTime.fst env pos
  have idx := WordTime.snd env pos
  refine WordTime.sumFin _ sz ?_
  have test := WordTime.ofFn (fun j : J => fun k => truthBit (p j.1 ((e j.1).elem k)))
    (fun j => j.2) (t.pull Sigma.fst old) idx
  exact (test.truthAnd (idx.lt (old.trans (hn.reindex Sigma.fst))).ofDecide).truthCount

theorem TestTime.subtype (t : TestTime x e p) (sz : SizeTime x e)
    (arg : ValueTime x e (fun i => (v i).val)) :
    ValueTime x (fun i => (e i).subtype (p i)) v := by
  unfold ValueTime
  simp only [Numbering.subtype_rank]
  exact t.before sz arg

theorem TestTime.subtypeVal (t : TestTime x e p) (sz : SizeTime x e)
    (arg : ValueTime x (fun i => (e i).subtype (p i)) v) :
    ValueTime x e (fun i => (v i).val) := by
  let cnt := fun i (a : V i) => ∑ j : Fin (e i).size,
    (if truthBit (p i ((e i).elem j) ∧ j.val < ((e i).rank a).val) then 1 else 0 : ℕ)
  let r := fun i => (((e i).subtype (p i)).rank (v i)).val
  have test : TestTime x e (fun i a => p i a ∧ cnt i a = r i) := by
    refine TestTime.build _ sz ?_
    intro J B _ y s a env ha
    have tj := t.pull s env
    exact (tj.apply ha).truthAnd
      (WordTime.equal (tj.before (sz.pull s env) ha) (arg.pull s env)).ofDecide
  refine test.unique sz ?_
  intro i a
  constructor
  · rintro ⟨hit,he⟩
    have heq : ((e i).subtype (p i)).rank ⟨a,hit⟩ =
        ((e i).subtype (p i)).rank (v i) := by
      apply Fin.ext
      rw [Numbering.subtype_rank]
      exact he
    exact congrArg Subtype.val (((e i).subtype (p i)).elem.symm.injective heq)
  · rintro rfl
    exact ⟨(v i).property, ((e i).subtype_rank (p i) (v i)).symm⟩

theorem MapTime.restrict {g : ∀ i, V i → W i}
    (h : MapTime x e f g) (src : SizeTime x e) (tgt : SizeTime x f)
    (t : TestTime x e p) :
    MapTime x (fun i => (e i).subtype (p i)) f (fun i v => g i v.val) := by
  refine MapTime.build _ (t.sizeSubtype src) tgt ?_
  intro J B _ y s v env arg
  exact (h.pull s env).apply (tgt.pull s env)
    ((t.pull s env).subtypeVal (src.pull s env) arg)

#print axioms TestTime.sizeSubtype
#print axioms TestTime.before
#print axioms TestTime.subtype
#print axioms TestTime.subtypeVal
#print axioms MapTime.restrict

end Andreev.Bit
