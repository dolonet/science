import NetKeyTime
import NetPadTime

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, NetVertex (s i) (d i)}

theorem LayoutTime.netCases (t : LayoutTime x s d)
    (arg : ValueTime x (fun i => netNumber (s i) (d i)) a)
    {B : Type} [Fintype B] (f : ∀ i, NetVertex (s i) (d i) → List B)
    (ret : ∀ (J : Type u) (r : J → I) (v : ∀ j, Lane (d (r j))),
      ValueTime (fun j => x (r j)) (fun j => laneNumber (d (r j))) v →
      WordTime (fun j => x (r j)) (fun j => f (r j) (.inl (v j))))
    (src : ∀ (J : Type u) (r : J → I) (v : ∀ j, Lane (d (r j))),
      ValueTime (fun j => x (r j)) (fun j => laneNumber (d (r j))) v →
      WordTime (fun j => x (r j)) (fun j => f (r j) (.inr (.inl (v j)))))
    (acc : ∀ (J : Type u) (r : J → I) (v : ∀ j, Fin (s (r j) + 1)),
      ValueTime (fun j => x (r j)) (fun j => Numbering.fin (s (r j)+1)) v →
      WordTime (fun j => x (r j)) (fun j => f (r j) (.inr (.inr (v j))))) :
    WordTime x (fun i => f i (a i)) := by
  let R := (i : I) × {b : Lane (d i) ⊕ Fin (s i + 1) // a i = .inr b}
  let back (i : R) := i.1
  refine ValueTime.sumCases t.lanes arg ?_ ?_
  · intro l
    exact (ret _ _ _ l).congr (fun _ => rfl)
      (fun j => congrArg (f j.1) j.2.property.symm)
  · intro w
    refine ValueTime.sumCases (t.reindex back).lanes w ?_ ?_
    · intro v
      refine (src _ (fun j => j.1.1) _ v).congr (fun _ => rfl) ?_
      intro j
      exact congrArg (f j.1.1) (j.1.2.property.trans (congrArg Sum.inr j.2.property)).symm
    · intro v
      refine (acc _ (fun j => j.1.1) _ v).congr (fun _ => rfl) ?_
      intro j
      exact congrArg (f j.1.1) (j.1.2.property.trans (congrArg Sum.inr j.2.property)).symm

theorem LayoutTime.keyTime (t : LayoutTime x s d)
    (arg : ValueTime x (fun i => netNumber (s i) (d i)) a) :
    WordTime x (fun i => marks (netKey (s i) (d i) (a i))) :=
  t.netCases arg (fun i j => marks (netKey (s i) (d i) j))
    (fun _ r _ v => (t.reindex r).returnKeyTime v)
    (fun _ r _ v => (t.reindex r).sourceKeyTime v)
    (fun _ r _ v => (t.reindex r).accKeyTime v)

theorem LayoutTime.tableTime (t : LayoutTime x s d) (big : ∀ i, 2*s i < 2^d i)
    (arg : ValueTime x (fun i => netNumber (s i) (d i)) a) :
    WordTime x (fun i => [(netRule (big i) (a i)).table]) :=
  t.netCases arg (fun i j => [(netRule (big i) j).table])
    (fun _ _ _ _ => WordTime.fixed _ [netReturnTable])
    (fun _ r _ v => (t.reindex r).sourceTable v)
    (fun _ r _ v => (t.reindex r).padTable (fun j => big (r j)) v)

#print axioms LayoutTime.netCases
#print axioms LayoutTime.keyTime
#print axioms LayoutTime.tableTime

end Andreev.Bit
