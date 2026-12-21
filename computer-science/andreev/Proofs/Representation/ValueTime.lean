import Numbering
import PolyEqual

namespace Andreev.Bit

variable {I J : Type*} {A B : Type} [Fintype A]
  {V W : I → Type} {x : I → List A} {y : J → List B}
  {e : ∀ i, Numbering (V i)} {f : ∀ i, Numbering (W i)}
  {a b : ∀ i, V i} {p : ∀ i, V i → Prop} {g : ∀ i, V i → W i}

theorem SizeTime.pull (h : SizeTime x e) (s : J → I) (env : WordTime y (fun j => x (s j))) :
    SizeTime y (fun j => e (s j)) := env.trans (WordTime.reindex h s)

theorem ValueTime.pull (h : ValueTime x e a) (s : J → I) (env : WordTime y (fun j => x (s j))) :
    ValueTime y (fun j => e (s j)) (fun j => a (s j)) := env.trans (WordTime.reindex h s)

theorem TestTime.pull (h : TestTime x e p) (s : J → I) (env : WordTime y (fun j => x (s j))) :
    TestTime y (fun j => e (s j)) (fun j => p (s j)) := env.trans (WordTime.reindex h s)

theorem MapTime.pull (h : MapTime x e f g) (s : J → I) (env : WordTime y (fun j => x (s j))) :
    MapTime y (fun j => e (s j)) (fun j => f (s j)) (fun j => g (s j)) :=
  env.trans (WordTime.reindex h s)

theorem ValueTime.eq (ha : ValueTime x e a) (hb : ValueTime x e b) :
    WordTime x (fun i => [truthBit (a i = b i)]) := by
  refine (WordTime.equal ha hb).congr (fun _ => rfl) ?_
  intro i
  apply congrArg (fun z => [z])
  apply Bool.eq_iff_iff.mpr
  rw [truthBit_iff,decide_eq_true_eq]
  exact ⟨fun h => (e i).elem.symm.injective (Fin.ext h), fun h => by rw [h]⟩

theorem ValueTime.cond {t : I → Bool} (test : WordTime x (fun i => [t i]))
    (ha : ValueTime x e a) (hb : ValueTime x e b) :
    ValueTime x e (fun i => if t i then a i else b i) := by
  refine (test.cond ha hb).congr (fun _ => rfl) ?_
  intro i
  cases h : t i <;> simp [h]

theorem MapTime.apply (h : MapTime x e f g) (width : SizeTime x f) (arg : ValueTime x e a) :
    ValueTime x f (fun i => g i (a i)) := by
  refine (WordTime.arrayEntry (fun i j => (f i).rank (g i ((e i).elem j)))
    (fun i => (e i).rank (a i)) h width arg).congr (fun _ => rfl) ?_
  intro i
  simp [Numbering.rank]

theorem TestTime.apply (h : TestTime x e p) (arg : ValueTime x e a) :
    WordTime x (fun i => [truthBit (p i (a i))]) := by
  refine (WordTime.ofFn (fun i j => truthBit (p i ((e i).elem j)))
    (fun i => (e i).rank (a i)) h arg).congr (fun _ => rfl) ?_
  intro i
  simp [Numbering.rank]

#print axioms SizeTime.pull
#print axioms ValueTime.pull
#print axioms TestTime.pull
#print axioms MapTime.pull
#print axioms ValueTime.eq
#print axioms ValueTime.cond
#print axioms MapTime.apply
#print axioms TestTime.apply

end Andreev.Bit
