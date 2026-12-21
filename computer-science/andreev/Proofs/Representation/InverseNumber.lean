import TableCost
import SearchNumber

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A]
  {V W : I → Type} {x : I → List A}
  {e : ∀ i, Numbering (V i)} {f : ∀ i, Numbering (W i)}
  {a : ∀ i, V i} {b : ∀ i, W i}

theorem TestTime.unique {p : ∀ i, V i → Prop} (test : TestTime x e p)
    (count : SizeTime x e) (h : ∀ i v, p i v ↔ v = a i) :
    ValueTime x e a := by
  have hex (i : I) := show ∃ v, p i v from ⟨_,(h i _).mpr rfl⟩
  have he : (fun i => (e i).first (p i) (hex i)) = a :=
    funext fun i => (h i _).mp ((e i).first_spec _ _)
  rw [← he]
  exact test.first count hex

/-- An injective map can be inverted on a supplied point of its image. -/
theorem MapTime.preimage {g : ∀ i, V i → W i}
    (time : MapTime x e f g) (src : SizeTime x e) (tgt : SizeTime x f)
    (inj : ∀ i, Function.Injective (g i))
    (arg : ValueTime x f (fun i => g i (a i))) : ValueTime x e a := by
  have test : TestTime x e (fun i v => g i v = g i (a i)) := by
    refine TestTime.build _ src ?_
    intro J B _ y s v env hv
    exact ((time.pull s env).apply (tgt.pull s env) hv).eq (arg.pull s env)
  exact test.unique src (fun i _ => (inj i).eq_iff)

/-- Write the entire inverse table from the table of a bijection. -/
theorem MapTime.inverse (g : ∀ i, V i ≃ W i)
    (time : MapTime x e f (fun i => g i)) (src : SizeTime x e) (tgt : SizeTime x f) :
    MapTime x f e (fun i => (g i).symm) := by
  refine MapTime.build _ tgt src ?_
  intro J B _ y s v env hv
  refine (time.pull s env).preimage (src.pull s env) (tgt.pull s env)
    (fun j => (g (s j)).injective) ?_
  simpa only [Equiv.apply_symm_apply] using hv

#print axioms TestTime.unique
#print axioms MapTime.preimage
#print axioms MapTime.inverse

end Andreev.Bit
