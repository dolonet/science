import Grid.RegisterLocal

/-! Local assignment buffers replace an initially empty vector.
Scalar register names remain accessible under this replacement. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {x : ι → Document l}
variable {u : ∀ i, Sub a b (x i).m (x i).t}

def Store.set (s : Store) (w : Bits) : Store := {s with vector := w}

def Expr.mute : Expr → Expr
  | .lit v => .lit v
  | .slot i => .slot i
  | .length => .length
  | .input p => .input p.mute
  | .peek _ => .lit 0
  | .digits p => .digits p.mute
  | .op a p q => .op a p.mute q.mute
  | .branch c p q => .branch c.mute p.mute q.mute
  | .loop n b a p => .loop n.mute b.mute a.mute p.mute

theorem Expr.mute_eq (p : Expr) (s : Store) :
    p.mute.eval s = p.eval (s.set []) := by
  induction p generalizing s with
  | lit | slot | length => rfl
  | peek _ => simp [mute,eval,bit,Store.set]
  | input p ih => rw [mute,eval,eval,ih]; rfl
  | digits p ih => rw [mute,eval,eval,ih]
  | op a p q hp hq => rw [mute,eval,eval,hp,hq]
  | branch c p q hc hp hq => rw [mute,eval,eval,hc,hp,hq]
  | loop n b a p hn hb ha hp =>
    rw [mute,eval,eval,hn,hb,ha]
    simp only [hp]; rfl

def Blank (C : Context ι) := ∀ i, (C i).vector = []

theorem Have.set {f : ι → ℕ} (h : Have C f) (hw : Blank C) (w : ι → Bits) :
    Have (fun i => (C i).set (w i)) f := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.mute,fun i => ?_⟩
  have he : ((C i).set (w i)).set [] = C i := by
    change (C i).set [] = C i
    rw [← hw i]; rfl
  rw [Expr.mute_eq,he,hp]

theorem Bound.set (h : Bound C x u) (hw : Blank C) (w : ι → Bits) :
    Bound (fun i => (C i).set (w i)) x u :=
  ⟨h.linked,fun j => (h.cells j).set hw w,fun j => (h.terms j).set hw w⟩

theorem Bound.restrict (h : Bound C x u) (σ : κ → ι) :
    Bound (C ∘ σ) (fun i => x (σ i)) (fun i => u (σ i)) :=
  ⟨fun i => h.linked (σ i),fun j => (h.cells j).restrict σ,fun j => (h.terms j).restrict σ⟩

theorem Bound.push (h : Bound C x u) (v : ι → ℕ) :
    Bound (fun i => (C i).push (v i)) x u :=
  ⟨h.linked,fun j => (h.cells j).push v,fun j => (h.terms j).push v⟩

end Grid.Register
