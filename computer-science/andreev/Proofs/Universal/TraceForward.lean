import TraceOrder
import DirectOrder
import OrderBound
import TraceBits

namespace Andreev.Bit

open DG29.TraceControls Andreev.Projection

private theorem forward_length {A K W : Type} [Field K] [Algebra Bit K]
    {s cap : ℕ} {U : (W → Bit) → (Fin s → Bool) → Prop}
    (t : TraceTable K W s cap U) (k : Numbering K) (w : Numbering W)
    (x : List A) (p : W → Bit) (v : Fin s → Bool)
    (size : x.length ≤ 20 * k.size^2) :
    (wordPair x (wordPair (switchWord w p) (List.ofFn v))).length ≤ 22 * k.size^2 := by
  let dataRank := k.elem.symm ∘ t.address
  let switchRank := k.elem.symm ∘ t.switch ∘ w.elem
  have dataBound : s ≤ k.size := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective dataRank (k.elem.symm.injective.comp t.address.injective)
  have switchBound : w.size ≤ k.size := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective switchRank
        (k.elem.symm.injective.comp (t.switch.injective.comp w.elem.injective))
  simp only [wordPair_length, switchWord, List.length_ofFn]
  have squareBound : k.size ≤ k.size^2 := by
    simpa [pow_two] using (Nat.le_mul_self k.size)
  omega

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)]
  {k : ∀ i, Numbering (K i)} {num : Numbering Bit} {s cap : I → ℕ}
  {r : ∀ i, TraceSolution (K i) (s i) (cap i)}
  {b : I → ℕ} {U : ∀ i, (Fin (b i) → Bit) → (Fin (s i) → Bool) → Prop}
  {t : ∀ i, TraceTable (K i) (Fin (b i)) (s i) (cap i) (U i)}

theorem TraceOrder.forwardOrder (h : TraceOrder x k num r)
    (size : ∀ i, (x i).length ≤ 20 * (k i).size^2) :
    OrderTime (fun z : (i : I) × (p : (r i).W → Bit) × {v // (r i).accepts p v} =>
      (k z.1).size)
      (fun z => wordPair (x z.1) (wordPair (switchWord (r z.1).index z.2.1)
        (List.ofFn z.2.2.val)))
      (fun z => bitTape (k z.1).elem ((((r z.1).table.equiv z.2.1).symm z.2.2).val)) := by
  let J := (i : I) × (p : (r i).W → Bit) × {v // (r i).accepts p v}
  let env := fun z : J => x z.1
  let program := fun z : J => switchWord (r z.1).index z.2.1
  let data := fun z : J => List.ofFn z.2.2.val
  have readEnv := WordTime.fst env (fun z => wordPair (program z) (data z))
  have readPair := WordTime.snd env (fun z => wordPair (program z) (data z))
  have readProgram := readPair.trans (WordTime.fst program data)
  have readData := readPair.trans (WordTime.snd program data)
  have encoded := h.encode J Sigma.fst (fun z => z.2.1) (fun z => z.2.2) readEnv
    ((switchWord_time_iff num (h.listing.size.pull Sigma.fst readEnv)).mp readProgram)
    (TestTime.ofBools readData)
  exact encoded.orderTime 22 (fun z =>
    forward_length (r z.1).table (k z.1) (r z.1).index (x z.1) z.2.1 z.2.2.val (size z.1))

theorem DirectOrder.forwardOrder (h : DirectOrder x k num t)
    (size : ∀ i, (x i).length ≤ 20 * (k i).size^2) :
    OrderTime (fun z : (i : I) × (p : Fin (b i) → Bit) × {v // U i p v} =>
      (k z.1).size)
      (fun z => wordPair (x z.1) (wordPair (switchWord (Numbering.fin (b z.1)) z.2.1)
        (List.ofFn z.2.2.val)))
      (fun z => bitTape (k z.1).elem ((((t z.1).equiv z.2.1).symm z.2.2).val)) := by
  let J := (i : I) × (p : Fin (b i) → Bit) × {v // U i p v}
  let env := fun z : J => x z.1
  let program := fun z : J => switchWord (Numbering.fin (b z.1)) z.2.1
  let data := fun z : J => List.ofFn z.2.2.val
  have readEnv := WordTime.fst env (fun z => wordPair (program z) (data z))
  have readPair := WordTime.snd env (fun z => wordPair (program z) (data z))
  have readProgram := readPair.trans (WordTime.fst program data)
  have readData := readPair.trans (WordTime.snd program data)
  have encoded := h.encode J Sigma.fst (fun z => z.2.1) (fun z => z.2.2) readEnv
    ((switchWord_time_iff num (h.listing.size.pull Sigma.fst readEnv)).mp readProgram)
    (TestTime.ofBools readData)
  exact encoded.orderTime 22 (fun z =>
    forward_length (t z.1) (k z.1) (Numbering.fin (b z.1)) (x z.1) z.2.1 z.2.2.val (size z.1))

end Andreev.Bit

#print axioms Andreev.Bit.TraceOrder.forwardOrder
#print axioms Andreev.Bit.DirectOrder.forwardOrder
