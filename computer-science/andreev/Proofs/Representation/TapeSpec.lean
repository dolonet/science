import ArrayCheck

namespace Andreev.Bit

open Andreev.Projection

/-- Use a proposition as a specification for the output bit of a machine. -/
noncomputable def truthBit (P : Prop) : Bool := by classical exact decide P

@[simp] theorem truthBit_iff (P : Prop) : truthBit P = true ↔ P := by
  simp [truthBit]

variable {K : Type} [Field K] {q k : ℕ}

theorem validTape_iff (e : Fin q ≃ K) (w : List Bool) :
    validArray (k+1) q w = true ↔ ∃ f : BoundedPolynomial K k, bitTape e f = w := by
  rw [validArray_iff]
  constructor
  · rintro ⟨a,rfl⟩
    let f := (boundedPolynomialEquiv k).symm (fun i => e (a i))
    have h (i : Fin (k+1)) : f.val.coeff i.val = e (a i) :=
      congrFun ((boundedPolynomialEquiv k).apply_symm_apply (fun j => e (a j))) i
    refine ⟨f,?_⟩
    change numericTable (fun i : Fin (k+1) => e.symm (f.val.coeff i.val)) = numericTable a
    exact congrArg numericTable (funext fun i => by rw [h,Equiv.symm_apply_apply])
  · rintro ⟨f,rfl⟩
    exact ⟨fun i => e.symm (f.val.coeff i.val),rfl⟩

def FitsMatrix (e : Fin q ≃ K) (M : Fin (q*q) → Bool) (f : BoundedPolynomial K k) : Prop :=
  ∀ i, M (finProdFinEquiv (i,e.symm (f.val.eval (e i)))) = true

def Eligible (e : Fin q ≃ K) (M : Fin (q*q) → Bool) (nz : Bool)
    (f : BoundedPolynomial K k) : Prop :=
  FitsMatrix e M f ∧ (nz = true → f.val ≠ 0)

/-- For an arbitrary string, accept exactly the canonical encodings of
fitting polynomials, with an optional exclusion of zero. -/
def AcceptTape (e : Fin q ≃ K) (k : ℕ) (M : Fin (q*q) → Bool) (nz : Bool) (w : List Bool) : Prop :=
  ∃ f : BoundedPolynomial K k, Eligible e M nz f ∧ bitTape e f = w

theorem acceptTape_encode (e : Fin q ≃ K) (M : Fin (q*q) → Bool) (nz : Bool)
    (f : BoundedPolynomial K k) :
    AcceptTape e k M nz (bitTape e f) ↔ Eligible e M nz f := by
  constructor
  · rintro ⟨g,hg,h⟩
    exact bitTape_injective e h ▸ hg
  · exact fun h => ⟨f,h,rfl⟩

noncomputable def tapeEquiv (e : Fin q ≃ K) (k : ℕ) (M : Fin (q*q) → Bool) (nz : Bool) :
    {f : BoundedPolynomial K k // Eligible e M nz f} ≃ {w // AcceptTape e k M nz w} :=
  Equiv.Set.image (bitTape e) {f : BoundedPolynomial K k | Eligible e M nz f} (bitTape_injective e)

theorem acceptTape_length (e : Fin q ≃ K) {M : Fin (q*q) → Bool} {nz : Bool} {w : List Bool}
    (h : AcceptTape e k M nz w) : w.length = (k+1)*q := by
  obtain ⟨f,_,rfl⟩ := h
  exact bitTape_length e f

#print axioms truthBit_iff
#print axioms validTape_iff
#print axioms FitsMatrix
#print axioms Eligible
#print axioms AcceptTape
#print axioms acceptTape_encode
#print axioms tapeEquiv
#print axioms acceptTape_length

end Andreev.Bit
