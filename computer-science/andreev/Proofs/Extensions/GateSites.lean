import PacketSetup
import GateSpec
import CandidateCode

namespace Andreev.MatrixGate

open Andreev.Subfield Andreev.Bit

theorem gate_room {r s P : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (fit : r * s ^ 2 ≤ P) : 4 ≤ P ∧ s ≤ P := by
  have square_le : s ^ 2 ≤ P := by
    calc
      s ^ 2 = 1 * s ^ 2 := by rw [one_mul]
      _ ≤ r * s ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ P := fit
  rw [pow_two] at square_le
  have s_le : s ≤ s * s := by
    simpa using Nat.mul_le_mul_left s (show 1 ≤ s by omega)
  exact ⟨(Nat.mul_le_mul hs hs).trans square_le, s_le.trans square_le⟩

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)] [∀ i, Algebra (F i) (K i)]
  [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)} {s r : I → ℕ}
  {q : ∀ i, Extension (F i) (K i) (r i)}

theorem choose_sites (ops : ExtensionTime x f k q) (size : WordTime x (fun i => marks (s i)))
    (hs : ∀ i, 2 ≤ s i) (fit : ∀ i, r i * s i ^ 2 ≤ Fintype.card (F i)) :
    ∃ a : ∀ i, Sites (q i) (Fin (s i)),
      MapTime x (fun i => Numbering.fin (s i)) k (fun i => (a i).x) := by
  have bound (i : I) : s i ≤ (f i).size := by
    rw [Numbering.size_card]
    exact (gate_room (q i).length (hs i) (fit i)).2
  let base (i : I) (j : Fin (s i)) : F i := (f i).elem (Fin.castLE (bound i) j)
  let a (i : I) : Sites (q i) (Fin (s i)) :=
    { x := fun j => algebraMap (F i) (K i) (base i j)
      inj := by
        intro j l eq
        have same := (f i).elem.injective ((algebraMap (F i) (K i)).injective eq)
        exact Fin.ext (congrArg (@Fin.val (f i).size) same)
      fix := fun j => (q i).σ.commutes (base i j)
      pos := by simpa using (show 1 ≤ s i by have := hs i; omega)
      fit := by simpa using fit i }
  refine ⟨a, MapTime.build _ size ops.ext.size ?_⟩
  intro J B _ y p j env arg
  have timed : ValueTime y (fun l => f (p l)) (fun l => base (p l) (j l)) := by
    simpa [ValueTime, base, Numbering.rank, Numbering.fin] using arg
  exact (ops.pull p env).lift timed

#print axioms Andreev.MatrixGate.gate_room
#print axioms Andreev.MatrixGate.choose_sites

end Andreev.MatrixGate
