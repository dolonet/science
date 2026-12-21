import ReflectionTime

namespace Andreev.Bit

open Andreev.Two
universe u

variable {I U : Type*} {A B : Type} {x : I → List A} {y : U → List B}
  {F J : I → Type} [∀ i, Field (F i)]
  {f : ∀ i, Numbering (F i)} {j : ∀ i, Numbering (J i)}
  {r : ∀ i, J i → Reflection (F i)}

structure ReflectionList (x : I → List A) (j : ∀ i, Numbering (J i))
    (f : ∀ i, Numbering (F i)) (r : ∀ i, J i → Reflection (F i)) : Prop where
  a : MapTime x j f (fun i a => (r i a).a)
  b : MapTime x j f (fun i a => (r i a).b)
  c : MapTime x j f (fun i a => (r i a).c)

variable [Fintype A]

theorem ReflectionList.pull (h : ReflectionList x j f r) (s : U → I)
    (env : WordTime y (fun u => x (s u))) :
    ReflectionList y (fun u => j (s u)) (fun u => f (s u)) (fun u => r (s u)) :=
  ⟨h.a.pull s env, h.b.pull s env, h.c.pull s env⟩

theorem ReflectionList.apply (h : ReflectionList x j f r) (sz : SizeTime x f)
    {a : ∀ i, J i} (ha : ValueTime x j a) :
    ReflectionTime x f (fun i => r i (a i)) :=
  ⟨h.a.apply sz ha, h.b.apply sz ha, h.c.apply sz ha⟩

theorem ReflectionList.build {I : Type u} {A : Type} [Fintype A] {x : I → List A}
    {F J : I → Type} [∀ i, Field (F i)]
    {f : ∀ i, Numbering (F i)} {j : ∀ i, Numbering (J i)} (r : ∀ i, J i → Reflection (F i))
    (src : SizeTime x j) (tgt : SizeTime x f)
    (entry : ∀ (T : Type u) {C : Type} [Fintype C] {z : T → List C} (s : T → I)
      (v : ∀ u, J (s u)), WordTime z (fun u => x (s u)) →
      ValueTime z (fun u => j (s u)) v →
      ReflectionTime z (fun u => f (s u)) (fun u => r (s u) (v u))) :
    ReflectionList x j f r := by
  constructor
  · exact MapTime.build _ src tgt fun T _ _ _ s v env hv => (entry T s v env hv).a
  · exact MapTime.build _ src tgt fun T _ _ _ s v env hv => (entry T s v env hv).b
  · exact MapTime.build _ src tgt fun T _ _ _ s v env hv => (entry T s v env hv).c

#print axioms ReflectionList
#print axioms ReflectionList.pull
#print axioms ReflectionList.apply
#print axioms ReflectionList.build

end Andreev.Bit
