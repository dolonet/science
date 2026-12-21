import WordFirst
import FiniteBranch
import BlockTime
import LayerTime

namespace Andreev.Bit

/-- Only indices are supplied to machines. A numbering fixes their
meaning for the proof, and may depend on the input instance. -/
structure Numbering (V : Type) where
  size : ℕ
  elem : Fin size ≃ V

def Numbering.fin (n : ℕ) : Numbering (Fin n) := ⟨n,Equiv.refl _⟩

def Numbering.ofEquiv {V : Type} {n : ℕ} (e : Fin n ≃ V) : Numbering V := ⟨n,e⟩

def Numbering.rank {V : Type} (e : Numbering V) (v : V) := e.elem.symm v

def Numbering.prod {V W : Type} (e : Numbering V) (f : Numbering W) : Numbering (V × W) :=
  ⟨e.size*f.size,finProdFinEquiv.symm.trans (Equiv.prodCongr e.elem f.elem)⟩

def Numbering.sum {V W : Type} (e : Numbering V) (f : Numbering W) : Numbering (V ⊕ W) :=
  ⟨e.size+f.size,finSumFinEquiv.symm.trans (Equiv.sumCongr e.elem f.elem)⟩

variable {I : Type*} {A : Type} {V W : I → Type} (x : I → List A)
  (e : ∀ i, Numbering (V i))

def SizeTime : Prop := WordTime x (fun i => marks (e i).size)

def ValueTime (v : ∀ i, V i) : Prop :=
  WordTime x (fun i => marks ((e i).rank (v i)).val)

def MapTime (f : ∀ i, Numbering (W i)) (g : ∀ i, V i → W i) : Prop :=
  WordTime x (fun i => numericTable (fun j => (f i).rank (g i ((e i).elem j))))

def TestTime (p : ∀ i, V i → Prop) : Prop :=
  WordTime x (fun i => List.ofFn (fun j => truthBit (p i ((e i).elem j))))

#print axioms Numbering.prod
#print axioms Numbering.sum
#print axioms ValueTime
#print axioms MapTime
#print axioms TestTime

end Andreev.Bit
