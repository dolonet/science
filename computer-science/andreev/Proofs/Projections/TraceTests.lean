import PacketTrace
import LayerSites

namespace Andreev.Direct

variable {F : Type} [Field F] {d M : ℕ}

def prior (b : TimeIndex d) : TimeIndex d := ⟨b.val-1, by omega⟩

def traceRead (hd : 0 < d) (u : Place d) : List (Place d) :=
  let a := prior u.1
  (stepRead hd a.val u.2.1 u.2.2).map (sourcePlace a u.1)

def traceTest (e : Fin (M+1) ↪ F) (hd : 0 < d) (z : ℕ → ℕ) (u : Place d)
    (x y : F) : Prop :=
  stepTest e hd (prior u.1).val u.2.1 u.2.2 x y ∧
  (u.1.val = d^2 → u.2.2 = false → ∃ j, x = e j ∧ j.val = z u.2.1.val)

def passTrace (e : Fin (M+1) ↪ F) (hd : 0 < d) (z : ℕ → ℕ) (f : Place d → F) : Prop :=
  ∀ u : Place d, u.1.val ≠ 0 → traceTest e hd z u (f u) (((traceRead hd u).map f).sum)

theorem trace_neighbors (hd : 0 < d) (u v : Place d) (time : u.1.val ≠ 0)
    (h : v ∈ traceRead hd u) : Adjacent u v := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  exact layer_sites hd (a := prior u.1) (b := u.1) (by simp only [prior]; omega)
    u.2.1 u.2.2 s hs

theorem trace_values (hd : 0 < d) (f : Place d → F) (b : TimeIndex d)
    (i : Position d) (c : Bool) :
    (traceRead hd (b,i,c)).map f =
      (stepRead hd (prior b).val i c).map (sourceValue (rowAt f (prior b)) (rowAt f b)) := by
  have eq : f ∘ sourcePlace (prior b) b = sourceValue (rowAt f (prior b)) (rowAt f b) := by
    funext s
    rcases s with ⟨_|_,i,c⟩ <;> rfl
  simp only [traceRead,List.map_map,eq]

theorem trace_tests (e : Fin (M+1) ↪ F) (hd : 0 < d) (z : ℕ → ℕ) (f : Place d → F) :
    passTrace e hd z f ↔ passSteps e hd f ∧
      ∀ i : Position d, ∃ j : Fin (M+1), f (Fin.last (d^2),i,false) = e j ∧ j.val = z i.val := by
  constructor
  · intro test
    constructor
    · intro a b hb i c
      have h := test (b,i,c) (show b.val ≠ 0 by omega)
      rw [trace_values] at h
      have ha : prior b = a := Fin.ext (by simp only [prior]; omega)
      simp only [traceTest,ha] at h
      exact h.1
    · intro i
      exact (test (Fin.last (d^2),i,false)
        (show d^2 ≠ 0 by positivity)).2 rfl rfl
  · rintro ⟨steps,finish⟩ ⟨b,i,c⟩ hb
    change b.val ≠ 0 at hb
    rw [trace_values]
    refine ⟨steps (prior b) b (by simp only [prior]; omega) i c,?_⟩
    change b.val = d^2 → c = false → _
    intro last h
    have eq : b = Fin.last (d^2) := Fin.ext last
    subst c b
    exact finish i

#print axioms trace_neighbors
#print axioms trace_values
#print axioms trace_tests

end Andreev.Direct
