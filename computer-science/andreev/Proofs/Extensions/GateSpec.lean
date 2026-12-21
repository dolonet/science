import GatePadded
import GateLabel

namespace Andreev.MatrixGate

open Andreev.Subfield Andreev.Projection Andreev.Bit DG285.Grid Matrix

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [DecidableEq K] {n s r k : ℕ} {q : Extension F K r} {a : Sites q (Fin s)}
  {b : OrbitBasis a} {g : Front a} {t : Tune q} {c : Circuit n s} {u : F}
  (S : Setting b g t (mat c u))

open Andreev.Network

variable {acc : (Fin n → Bool) → Prop}

structure Spec (Z : Finset K) (T : ReadableTable K k acc) : Prop where
  cells : T.matrix = (fun z y => truthBit (y ∈ lists S Z z))
  addr : T.address = address a c
  one : ∀ i d, T.symbols i d = {label g b t c Z i d}
  back : ∀ x, (T.equiv.symm x).val.val =
    rootProduct Z * S.poly (vector F (eval c x.val))

theorem create (hu : Good u) (Z : Finset K) (hd : Disjoint (b.rows g) Z)
    (hk : Z.card + g.A.card = k + 1) (eq : ∀ x, accepted c x ↔ acc x) :
    ∃ T : ReadableTable K k acc, Spec S Z T := by
  obtain ⟨e,back,read⟩ := padded S hu Z hd hk
  let changeAcc : {x // accepted c x} ≃ {x // acc x} :=
    Equiv.subtypeEquiv (Equiv.refl _) eq
  have lab := label_spec S Z hd
  obtain ⟨T, cells, addr, one, inv⟩ := Andreev.OddPack.from_singleton
    (lists S Z) (address a c) (label g b t c Z) (fun i => (lab i).1) (fun i => (lab i).2)
    (e.trans changeAcc) read
  refine ⟨T,cells,addr,one,fun x => ?_⟩
  rw [inv]
  exact back (changeAcc.symm x)

#print axioms Spec
#print axioms create

end Andreev.MatrixGate
