import LayerBounds

namespace Andreev.Unroll

open Andreev.Bit

variable {b d : ℕ} {C : Type} (r : LayerRule C d) (e : C ≃ Fin b)

def indicator (c : C) (a : ℕ) := decide ((e c).val = a)

def oneHot (c : C) (a : Fin b) := indicator e c a.val

theorem oneHot_injective : Function.Injective (oneHot e) := by
  intro c c' h
  have he := congrFun h (e c')
  simp [oneHot, indicator] at he
  exact e.injective (Fin.ext he)

noncomputable def recover := Function.extend (oneHot e) id (fun _ => r.start none)

theorem recover_oneHot (c : C) : recover r e (oneHot e c) = c :=
  (oneHot_injective e).extend_apply id _ c

def seedSymbol (v : Option Bool) (inside : Bool) (w : Bool) : Option (Bool ⊕ Bool) :=
  match v with
  | some z => some (.inl z)
  | none => if inside then some (.inr w) else none

def seedFunction (v : Option Bool) (inside : Bool) (a : ℕ) (u : Port d b → Bool) : Bool :=
  indicator e (r.start (seedSymbol v inside (u (.inl (),e (r.start none))))) a

noncomputable def nextFunction (z : Fin (2*d+1)) (a : ℕ) (u : Port d b → Bool) : Bool :=
  indicator e (r.update z (fun s => recover r e (fun c => u (s,c)))) a

noncomputable def lastFunction (u : Port d b → Bool) : Bool :=
  r.read (recover r e (fun c => u (.inl (),c)))

noncomputable def rowTable (x : List Bool) (n t j a : ℕ) : (Port d b → Bool) → Bool :=
  if t = 0 then seedFunction r e (x.get? j) (decide (j < x.length+n)) a
  else nextFunction r e (zone d j) a

noncomputable def programTable (x : List Bool) (L n T i : ℕ) : (Port d b → Bool) → Bool :=
  if i < basePos b L (T+1) then
    rowTable r e x n (timePos b L i) (colPos b L i) (symPos b L i)
  else lastFunction r e

noncomputable def layerProgram (x : List Bool) (L n T : ℕ) :
    Program (Port d b) n (basePos b L (T+1)+1) where
  ports i a := ⟨_,programPort_lt L x.length n T i.val a⟩
  table i := programTable r e x L n T i.val

#print axioms oneHot_injective
#print axioms recover_oneHot
#print axioms layerProgram

end Andreev.Unroll
