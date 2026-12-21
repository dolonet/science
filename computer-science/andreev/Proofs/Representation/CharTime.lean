import CubeTime
import CharNormalize
import CharAnchor

namespace Andreev.Bit

open Multiplicative

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {E : I → Type} [∀ i, Field (E i)] {z : ∀ i, Numbering (E i)}
  {χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3)} {v : ∀ i, E i}

def CharTime (x : I → List A) (z : ∀ i, Numbering (E i))
    (χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3)) : Prop :=
  MapTime x z (fun _ => colorNum) (fun i => charValue (χ i))

theorem FieldTime.charTable (field : FieldTime x z) (coeff : ValueTime x z v)
    (kernel : ∀ i, CubicKernel (χ i)) (one : ∀ i, charValue (χ i) (v i) = 1) :
    CharTime x z χ := by
  classical
  refine MapTime.build _ field.size colorTimeField.size ?_
  intro J B _ w s a env ha
  have f := field.pull s env
  have color (k : ZMod 3) : ValueTime w (fun _ => colorNum) (fun _ => k) :=
    WordTime.fixed w _
  have split := ValueTime.iteProp (f.isCube (f.div ha (coeff.pull s env))) (color 1) (color 2)
  refine (ValueTime.iteProp (f.isCube ha) (color 0) split).congr (fun _ => rfl) ?_
  intro j
  simp only [charValue_formula (kernel (s j)) (one (s j))]

theorem CharTime.apply (h : CharTime x z χ) (a : ValueTime x z v) :
    ValueTime x (fun _ => colorNum) (fun i => charValue (χ i) (v i)) :=
  MapTime.apply h colorTimeField.size a

theorem CharTime.pull {J : Type*} {B : Type} {y : J → List B} (h : CharTime x z χ)
    (s : J → I) (env : WordTime y (fun j => x (s j))) :
    CharTime y (fun j => z (s j)) (fun j => χ (s j)) :=
  MapTime.pull h s env

/-- Fix the character by prescribing the value one at the first noncube. -/
theorem FieldTime.cubicCharacter [∀ i, Fintype (E i)] (field : FieldTime x z)
    (divides : ∀ i, 3 ∣ Fintype.card (E i) - 1) :
    ∃ χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3), CharTime x z χ ∧
      (∀ i, CubicKernel (χ i)) ∧ ∀ i, ∃ v, charValue (χ i) v = 1 := by
  obtain ⟨v,hv,nc⟩ := field.firstNoncube (fun i => noncube_exists (divides i))
  choose ψ kernel one using fun i => normalize_cubic (divides i) (v i) (nc i)
  exact ⟨ψ,field.charTable hv kernel one,kernel,fun i => ⟨_,one i⟩⟩

#print axioms CharTime
#print axioms FieldTime.charTable
#print axioms CharTime.apply
#print axioms CharTime.pull
#print axioms FieldTime.cubicCharacter

end Andreev.Bit
