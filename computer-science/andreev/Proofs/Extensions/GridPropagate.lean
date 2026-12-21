import GridComponents
import GridFixed
import GridDefect

namespace Andreev.Lines

open Polynomial DG285.Plane

variable {F K T I : Type} [Field F] [Fintype F] [Field K] [Fintype T] [DecidableEq T]

/-- Both components use the same selected columns. No choice of coordinates
for the whole ambient field is needed. -/
theorem propagate_pair (t : Tower F K) (a : T → K) (inj : Function.Injective a)
    (b : I → K) (p : K[X]) (deg : p.natDegree < Fintype.card T)
    (nodes : ∀ i, ∃ l r u v, a i = t.pt l r ∧ p.eval (a i) = t.pair u v)
    (tests : ∀ i, ∃ l r u v, b i = t.pt l r ∧ p.eval (b i) = t.pair u v)
    (x : K) (hx : defect t.σ a x ∈
      Submodule.span K (Set.range (fun i => defect t.σ a (b i)))) :
    ∃ u v, p.eval x = t.pair u v := by
  obtain ⟨U, V, hu, hv, eq, sep⟩ := partial_components t p
  have fix (y : K) (h : ∃ l r u v, y = t.pt l r ∧ p.eval y = t.pair u v) :
      t.σ (U.eval y) = U.eval y ∧ t.σ (V.eval y) = V.eval y := by
    obtain ⟨l,r,u,v,rfl,hp⟩ := h
    obtain ⟨e,f⟩ := sep l r u v hp
    rw [e,f,t.fix,t.fix]
    exact ⟨rfl,rfl⟩
  have su := defect_span t.σ a inj U (hu.trans_lt deg)
    (fun i => (fix _ (nodes i)).1) b (fun i => (fix _ (tests i)).1) x hx
  have sv := defect_span t.σ a inj V (hv.trans_lt deg)
    (fun i => (fix _ (nodes i)).2) b (fun i => (fix _ (tests i)).2) x hx
  obtain ⟨u,eu⟩ := (tower_fixed t _).mp su
  obtain ⟨v,ev⟩ := (tower_fixed t _).mp sv
  exact ⟨u,v,by rw [eq,eval_add,eval_mul,eval_C,eu,ev]; rfl⟩

#print axioms propagate_pair

end Andreev.Lines
