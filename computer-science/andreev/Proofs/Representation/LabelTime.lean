import RoutePredicate
import SafeRoutes

namespace Andreev.Bit

open Andreev.Routing

def Numbering.seed {V : Type} (e : Numbering V) : Numbering (Seed V) :=
  e.prod (e.prod (e.prod e))

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} {e : ∀ i, Numbering (K i)} {s : ∀ i, Seed (K i)} {a : ∀ i, K i}

theorem SizeTime.seed (n : SizeTime x e) : SizeTime x (fun i => (e i).seed) :=
  n.prod (n.prod (n.prod n))

theorem FieldTime.labelTime [∀ i, Field (K i)] (field : FieldTime x e)
    (hs : ValueTime x (fun i => (e i).seed) s) (ha : ValueTime x e a) :
    ValueTime x e (fun i => Andreev.Routing.label (s i) (a i)) := by
  unfold Numbering.seed at hs
  have n := field.size
  have v := n.prod n
  have b := hs.snd (n.prod v)
  have c := b.snd v
  have deg1 := field.mul (b.fst v) ha
  have deg2 := field.mul (c.fst n) (field.pow ha (WordTime.fixed x (marks 2)))
  have deg3 := field.mul (c.snd n) (field.pow ha (WordTime.fixed x (marks 3)))
  exact field.add (field.add (field.add (hs.fst (n.prod v)) deg1) deg2) deg3

theorem FieldTime.locations [∀ i, Field (K i)] (field : FieldTime x e)
    (hs : ValueTime x (fun i => (e i).seed) s) {g : ∀ i, K i → Option (K i)}
    (hg : MapTime x e (fun i => (e i).option) g) :
    MapTime x e (fun i => (e i).option) (fun i => g i ∘ Andreev.Routing.label (s i)) := by
  refine MapTime.build _ field.size field.size.option ?_
  intro J B _ y r a env arg
  have fld := field.pull r env
  exact (hg.pull r env).apply fld.size.option (fld.labelTime (hs.pull r env) arg)

#print axioms Numbering.seed
#print axioms SizeTime.seed
#print axioms FieldTime.labelTime
#print axioms FieldTime.locations

end Andreev.Bit
