import TwoReadings
import TraceControls

namespace Andreev.Two

open DG29.TraceControls

variable {F K X Y D R B : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype Y] [Fintype D] [Fintype B]
  [CharP K 2] [Algebra F K] [Algebra Bit F] [Algebra Bit K] [IsScalarTower Bit F K]
  {m l : ℕ} {T : Finset K}

structure ControlData (S : RowSystem F K X Y D R T) (l : ℕ)
    (hK : Fintype.card K = 2 ^ (2 * m)) (M : (X → F) →ₗ[F] (X → F))
    (coord : F ≃ₗ[Bit] (Fin m → Bit)) (π : B ↪ R × Fin m) where
  size : T.card = 2 * l
  transfer : S.TransferProperty l M
  data : ∀ a d, M a (S.site (.inl d)) = 0
  checks : Set (Outside T)
  switches : Set checks
  shift : (switches → Bit) ≃ₗ[Bit] (B → Bit)
  total : Nat.card checks = (4 * l - Fintype.card D) * m
  count : Nat.card switches = Fintype.card B
  unique : ∀ a u, ∃! U : Poly K (3 * l), S.constraints (3 * l) U = (a, 0, 0) ∧
    ∀ i : checks, check hK l T i.val.val U = zeroExtend switches u i
  both : ∀ j : switches, Function.Surjective (symbolCheck hK T j.val.val.val)
  offset : ∀ a u (U : Poly K (3 * l)), S.constraints (3 * l) U = (a, 0, 0) →
    (∀ i : checks, check hK l T i.val.val U = zeroExtend switches u i) →
    S.readout (3 * l) coord π U =
      (fun j => coord (M a (S.site (.inr (π j).1))) (π j).2) + shift u

theorem control_data (S : RowSystem F K X Y D R T)
    (hT : T.card = 2 * l) (hsize : 2 * T.card ≤ 2 ^ m)
    (hF : Fintype.card F = 2 ^ m) (hK : Fintype.card K = 2 ^ (2 * m))
    (M : (X → F) →ₗ[F] (X → F)) (hdata : ∀ a d, M a (S.site (.inl d)) = 0)
    (htransfer : S.TransferProperty l M) (coord : F ≃ₗ[Bit] (Fin m → Bit))
    (π : B ↪ R × Fin m) : Nonempty (ControlData S l hK M coord π) := by
  obtain ⟨I,J,Φ,t,c,h,b,o⟩ :=
    independentControls S hT hsize hF hK M hdata htransfer coord π
  exact ⟨hT,htransfer,hdata,I,J,Φ,t,c,h,b,o⟩

namespace ControlData

variable {S : RowSystem F K X Y D R T} {hK : Fintype.card K = 2 ^ (2 * m)}
  {M : (X → F) →ₗ[F] (X → F)} {coord : F ≃ₗ[Bit] (Fin m → Bit)} {π : B ↪ R × Fin m}
  (c : ControlData S l hK M coord π)

def Fits (a : X → F) (u : c.switches → Bit) (U : Poly K (3*l)) : Prop :=
  S.constraints (3*l) U = (a,0,0) ∧
    ∀ i : c.checks, check hK l T i.val.val U = zeroExtend c.switches u i

noncomputable def answer (a : X → F) (u : c.switches → Bit) : Poly K (3*l) :=
  (c.unique a u).exists.choose

theorem fits (a : X → F) (u : c.switches → Bit) : c.Fits a u (c.answer a u) :=
  (c.unique a u).exists.choose_spec

theorem eq_answer {a : X → F} {u : c.switches → Bit} {U : Poly K (3*l)}
    (h : c.Fits a u U) : U = c.answer a u := (c.unique a u).unique h (c.fits a u)

end ControlData

#print axioms control_data
#print axioms ControlData.fits
#print axioms ControlData.eq_answer

end Andreev.Two
