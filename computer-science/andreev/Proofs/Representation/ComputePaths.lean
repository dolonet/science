import SafePredicate

namespace Andreev.Bit

open Andreev.Word Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {N K : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {n : ∀ i, Numbering (N i)} {e : ∀ i, Numbering (K i)}
  {a b : ∀ i, N i → K i}
  {r : ∀ i, Option (K i) → Option (K i) → Finset (Option (K i))}
  {g : ∀ i, K i → Option (K i)}

theorem RouteTime.paths (h : RouteTime x e r) (q : SizeTime x e) (l : SizeTime x n)
    (ha : MapTime x n e a) (hb : MapTime x n e b)
    (hg : MapTime x e (fun i => (e i).option) g) :
    TestTime x (fun i => (n i).prod (e i).option)
      (fun i p => p.2 ∈ r i (g i (a i p.1)) (g i (b i p.1))) := by
  refine TestTime.build _ (l.prod q.option) ?_
  intro J B _ y s p env arg
  have size := q.pull s env
  have v := arg.fst size.option
  have loc := hg.pull s env
  have left := loc.apply size.option ((ha.pull s env).apply size v)
  have right := loc.apply size.option ((hb.pull s env).apply size v)
  exact (h.pull s env).apply size left right (arg.snd size.option)

#print axioms RouteTime.paths

end Andreev.Bit
