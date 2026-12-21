import GraphTable

namespace Andreev.Bit

def orderedPair (F : Type) : (F × F) ≃ (Fin 2 → F) where
  toFun x j := if j = 0 then x.1 else x.2
  invFun v := (v 0, v 1)
  left_inv x := by simp
  right_inv v := by
    funext j
    by_cases h : j = 0
    · simp [h]
    · have h1 : j = 1 := by omega
      simp [h1]

def Numbering.two {F : Type} (f : Numbering F) : Numbering (Fin 2 → F) :=
  Numbering.ofEquiv ((f.prod f).elem.trans (orderedPair F))

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} {f : ∀ i, Numbering (F i)} {a : ∀ i, Fin 2 → F i}

theorem SizeTime.two (h : SizeTime x f) : SizeTime x (fun i => (f i).two) := h.prod h

theorem ValueTime.two (h : SizeTime x f) (zero : ValueTime x f (fun i => a i 0))
    (one : ValueTime x f (fun i => a i 1)) :
    ValueTime x (fun i => (f i).two) a :=
  zero.pair one h

theorem ValueTime.atTwo (ha : ValueTime x (fun i => (f i).two) a) (h : SizeTime x f)
    {j : I → Fin 2} (hj : ValueTime x (fun _ => Numbering.fin 2) j) :
    ValueTime x f (fun i => a i (j i)) := by
  have pair : ValueTime x (fun i => (f i).prod (f i)) (fun i => (a i 0, a i 1)) := ha
  have test := hj.eq (b := fun _ => 0) (WordTime.fixed x _)
  refine (ValueTime.iteProp test (pair.fst h) (pair.snd h)).congr (fun _ => rfl) ?_
  intro i
  by_cases he : j i = 0
  · simp [he]
  · have h1 : j i = 1 := by omega
    simp [h1]

#print axioms orderedPair
#print axioms Numbering.two
#print axioms SizeTime.two
#print axioms ValueTime.two
#print axioms ValueTime.atTwo

end Andreev.Bit
