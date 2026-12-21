import PathStep
import MatchCountdown
import WidthTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {d h v : I → ℕ} {p : ∀ i, ForwardMatch (portWidth (d i))}

theorem MatchTime.atPath (g : MatchTime x p)
    (depth : WordTime x (fun i => marks (d i))) (height : WordTime x (fun i => marks (h i)))
    (path : WordTime x (fun i => marks (v i))) (le : ∀ i, h i ≤ d i) :
    MatchTime x (fun i => (p i).atPath (h i) (v i)) := by
  let m := fun i r => portWidth (h i + r)
  let a := fun i r => (p i).atPath (h i + r) (v i / 2^r)
  have size : WordTime x (fun i => marks (portWidth (d i))) := g.size
  suffices run : MatchTime x (fun i => a i 0) by simpa [a] using run
  refine MatchTime.countdown m a (depth.sub height) size ?_ ?_ ?_
  · intro i r hr
    exact portWidth_mono (show h i + r ≤ d i by have := le i; omega)
  · have init (l : I → ℕ) (e : l = d) :
        MatchTime x (fun i => (p i).atPath (l i) (v i / 2^(d i - h i))) := by
      subst l
      simpa only [ForwardMatch.atRoot] using g
    exact init (fun i => h i + (d i - h i)) (funext fun i => Nat.add_sub_of_le (le i))
  · intro J B _ y s r env ticks old
    have lt (j : J) : h (s j) + (r j).val < d (s j) := by
      have := (r j).isLt
      omega
    have bound := env.trans (size.reindex s)
    have pow := WordTime.twoBelow bound ticks (fun j => by have := lt j; omega)
    have bit := WordTime.pathBit (env.trans (path.reindex s)) pow
    have level := (env.trans (height.reindex s)).add ticks
    have sz := WordTime.portBelow bound level (fun j => (lt j).le)
    have next := old.child bit (m := fun j => m (s j) (r j).val) sz
    convert next using 1
    funext j
    exact (p (s j)).branchStep (v (s j)) (r j).val (lt j)

#print axioms MatchTime.atPath

end Andreev.Bit
