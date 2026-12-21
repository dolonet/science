import MonicArray
import FieldVerifier

namespace Andreev.Bit

open DG285.Membership.FieldInput

structure RawMatrix where
  p : ℕ
  d : ℕ
  lower : List Bool
  cells : List Bool

structure MatrixData where
  p : ℕ
  [hp : Fact p.Prime]
  f : Polynomial (ZMod p)
  hm : f.Monic
  M : Fin (Q f * Q f) → Bool

attribute [instance] MatrixData.hp

def MatrixData.raw (t : MatrixData) : RawMatrix :=
  ⟨t.p,t.f.natDegree,numericTable (lowerArray t.f),List.ofFn t.M⟩

theorem MatrixData.raw_injective : Function.Injective MatrixData.raw := by
  rintro @⟨p,hp,f,hf,M⟩ @⟨q,hq,g,hg,N⟩ h
  simp only [MatrixData.raw,RawMatrix.mk.injEq] at h
  obtain ⟨rfl,d,c,m⟩ := h
  have eq := monicArray_injective hf hg d c
  subst g
  cases List.ofFn_injective m
  rfl

def RawMatrix.shaped (r : RawMatrix) : Prop :=
  r.p.Prime ∧ validArray r.d r.p r.lower = true ∧ r.cells.length = (r.p ^ r.d)^2

/-- No irreducibility condition is used to parse the two arrays. -/
theorem RawMatrix.shaped_iff (r : RawMatrix) :
    r.shaped ↔ ∃ t : MatrixData, t.raw = r := by
  constructor
  · rcases r with ⟨p,d,w,c⟩
    rintro ⟨hp,hl,hc⟩
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨f,⟨hf,hd,he⟩,_⟩ := monicArray_iff.mp hl
    have H : c.length = Q f * Q f := by
      change c.length = (p^d)^2 at hc
      rw [Q,hd,← pow_two,hc]
    let M (i : Fin (Q f * Q f)) := c.get (Fin.cast H.symm i)
    refine ⟨⟨p,f,hf,M⟩,?_⟩
    have hm : List.ofFn M = c := (List.ofFn_congr H c.get).symm.trans (List.ofFn_get _)
    change RawMatrix.mk p f.natDegree (numericTable (lowerArray f)) (List.ofFn M) = _
    rw [RawMatrix.mk.injEq]
    exact ⟨rfl,hd,he,hm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t.hp.out,validArray_iff.mpr ⟨_,rfl⟩,by simp [MatrixData.raw,Q,pow_two]⟩

def RawMatrix.valid (r : RawMatrix) : Prop :=
  ∃ t : MatrixData, t.raw = r ∧ Irreducible t.f

theorem MatrixData.valid_iff (t : MatrixData) : t.raw.valid ↔ Irreducible t.f := by
  constructor
  · rintro ⟨s,h,hs⟩
    cases raw_injective h
    exact hs
  · exact fun h => ⟨t,rfl,h⟩

#print axioms MatrixData.raw_injective
#print axioms RawMatrix.shaped_iff
#print axioms RawMatrix.valid
#print axioms MatrixData.valid_iff

end Andreev.Bit
