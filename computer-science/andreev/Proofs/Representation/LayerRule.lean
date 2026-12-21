import StackWindow

namespace Andreev.Unroll

open Turing Andreev.Bit

/-- All layers have the same finite alphabet. Only the capped position
and the indicated columns of the preceding layer are read. -/
structure LayerRule (C : Type) (d : ℕ) where
  start : Option (Bool ⊕ Bool) → C
  update : Fin (2*d+1) → (Slot d → C) → C
  read : C → Bool

variable {C : Type} {d : ℕ}

def LayerRule.row (r : LayerRule C d) (u : List (Bool ⊕ Bool)) (last : ℕ) : ℕ → ℕ → C
  | 0,j => r.start (u.get? j)
  | t+1,j => r.update (zone d j)
      (fun a => r.row u last t (min (locate d j a) last))

def LayerRule.answer (r : LayerRule C d) (u : List (Bool ⊕ Bool)) (T : ℕ) : Bool :=
  r.read (r.row u (u.length+d*T) T 0)

def machineRule (m : FinTM2) (d : ℕ) (i : Bool ⊕ Bool ≃ m.Γ m.k₀)
    (o : Bool ≃ m.Γ m.k₁) : LayerRule (Column m) d where
  start a := ((some m.main,m.initialState), fun k =>
    if h : k = m.k₀ then cast (congrArg (fun j => Option (m.Γ j)) h.symm) (a.map i)
    else none)
  update := localRule m d
  read c := ((c.2 m.k₁).map o.symm).getD false

theorem machineRule_update (m : FinTM2) (d : ℕ)
    (i : Bool ⊕ Bool ≃ m.Γ m.k₀) (o : Bool ≃ m.Γ m.k₁)
    (h : ∀ l, budget (m.m l) ≤ d) (c : m.Cfg) (j : ℕ) :
    (machineRule m d i o).update (zone d j) (fun u => column m c (locate d j u)) =
      column m (frozen m c) j := localRule_step m d h c j

#print axioms machineRule_update
end Andreev.Unroll
