import CompactPanel
import PanelTime
import WordCompare

namespace Andreev.Bit.Compact

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d : I → ℕ} {a : ∀ i, PackSite (d i)} {y : ∀ i, Wire (d i) → Bool}

/-- Collect a fixed number of Boolean observations into one alphabet symbol. -/
private theorem readTuple {n : ℕ} {f : I → Fin n → Bool}
    (read : ∀ j, WordTime x (fun i => [f i j])) :
    WordTime x (fun i => [f i]) := by
  induction n with
  | zero =>
    exact (WordTime.fixed x [fun j : Fin 0 => j.elim0]).congr
      (fun _ => rfl) (fun i => congrArg (fun z => [z]) (funext fun j => j.elim0))
  | succ n ih =>
    have tail := ih (f := fun i j => f i j.succ) (fun j => read j.succ)
    have tuple := (read 0).two (D := Fin (n+1) → Bool) tail (fun (head : Bool) (rest : Fin n → Bool) =>
      Fin.cons head rest)
    refine tuple.congr (fun _ => rfl) ?_
    intro i
    exact congrArg (fun z => [z]) (Fin.cons_self_tail (f i))

private theorem finiteSize (n : ℕ) : SizeTime x (fun _ => Numbering.fin n) :=
  WordTime.fixed x (marks n)

private theorem boolSize : SizeTime x (fun _ => Numbering.bool) :=
  WordTime.fixed x (marks 2)

private theorem boolTruth (b : Bool) : truthBit (b = true) = b :=
  Bool.eq_iff_iff.mpr (truthBit_iff _)

/-- Read one literal selector digit from a timed compact site.
The site residue and the addressed slot determine whether to decode a leaf. -/
theorem controlDigit_time (l : LayoutTime x s d)
    (site : ValueTime x (fun i => siteNumber (d i)) a)
    (wire : TestTime x (fun i => wireNumber (d i)) (fun i j => y i j = true))
    {q : ∀ i, PackIndex (d i)} (pos : ValueTime x (fun i => placeNumber (d i)) q)
    {hi send : I → Bool} (high : ValueTime x (fun _ => Numbering.bool) hi)
    (sending : ValueTime x (fun _ => Numbering.bool) send) :
    WordTime x (fun i => [codeDigit (control (a i) (y i) (q i) (send i)) (hi i)]) := by
  have pairSize := boolSize.prod (l.placeSize.prod boolSize)
  have slot := pos.fst (finiteSize 4)
  have pin := pos.snd (finiteSize 4)
  have residue := site.snd (finiteSize 64)
  have read (k : Fin 6) : WordTime x (fun i => [y i (.inr (.inr (.inl ((q i).1,k))))]) := by
    have digit : ValueTime x (fun _ => Numbering.fin 6) (fun _ => k) :=
      WordTime.fixed x (marks k.val)
    have whereBit : ValueTime x (fun i => wireNumber (d i))
        (fun i => .inr (.inr (.inl ((q i).1,k)))) :=
      ValueTime.inr pairSize (ValueTime.inr (finiteSize 1) (slot.pair digit (finiteSize 6)).inl)
    simpa only [boolTruth] using wire.apply whereBit
  have digits := readTuple read
  have key := digits.two pin.toSymbol Prod.mk
  have flags := high.toSymbol.two sending.toSymbol Prod.mk
  have slotWord : WordTime x (fun i => marks (q i).1.val) := slot
  have residueWord : WordTime x (fun i => marks (a i).2.val) := residue
  have height := ((slotWord.mul (WordTime.fixed x (marks 64))).add residueWord).equal l.depth
  refine (height.two (key.two flags Prod.mk) (fun leaf args =>
    codeDigit (if leaf then leafCode args.1.1 args.1.2 else
      gateCode args.1.1 args.1.2 args.2.2) args.2.1)).congr (fun _ => rfl) ?_
  intro i
  simp [control]

end Andreev.Bit.Compact

#print axioms Andreev.Bit.Compact.controlDigit_time
