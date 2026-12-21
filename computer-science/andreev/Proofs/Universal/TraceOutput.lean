import TraceListing

namespace Andreev.Bit
open DG29.TraceControls

/-- The six tapes of the common trace table, in listing order. -/
noncomputable def traceOutput {K W : Type} [Field K] [Algebra Bit K] {s cap : ℕ}
    {U : (W → Bit) → (Fin s → Bool) → Prop}
    (k : Numbering K) (w : Numbering W) (num : Numbering Bit)
    (t : TraceTable K W s cap U) :=
  wordPair (marks w.size) <|
  wordPair (numericTable fun j => k.rank (t.address j)) <|
  wordPair (numericTable fun j => k.rank (t.switch (w.elem j))) <|
  wordPair (wordPair (numericTable fun j => k.rank (t.label j false))
    (numericTable fun j => k.rank (t.label j true))) <|
  wordPair (numericTable fun j =>
    let z := (w.prod k).elem j
    num.rank (t.plane z.1 z.2)) <|
  List.ofFn fun j =>
    let z := (k.prod k).elem j
    truthBit (z.2 ∈ t.rows 0 z.1)

variable {I : Type*} {A : Type} {K W : I → Type} [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)]
  {s cap : I → ℕ} {U : ∀ i, (W i → Bit) → (Fin (s i) → Bool) → Prop}

theorem TraceListing.output [Fintype A] {x : I → List A}
    {k : ∀ i, Numbering (K i)} {w : ∀ i, Numbering (W i)} {num : Numbering Bit}
    {t : ∀ i, TraceTable (K i) (W i) (s i) (cap i) (U i)}
    (h : TraceListing x k w num t) :
    WordTime x (fun i => traceOutput (k i) (w i) num (t i)) :=
  WordTime.pair h.size <|
  WordTime.pair h.address <|
  WordTime.pair h.switch <|
  WordTime.pair (WordTime.pair (h.label false) (h.label true)) <|
  WordTime.pair h.plane h.cells

#print axioms traceOutput
#print axioms TraceListing.output

end Andreev.Bit
