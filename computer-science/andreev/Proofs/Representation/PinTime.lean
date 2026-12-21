import NetTime

namespace Andreev.Bit

open Andreev.Unroll Andreev.Network Andreev.Network.Native

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}

private theorem timeWire (hn : WordTime x (fun i => marks (n i)))
    {j : ∀ i, Fin (m i)} (hj : ValueTime x (fun i => Numbering.fin (m i)) j)
    (u : Fin 3) (v : Fin 4) :
    ValueTime x (fun i => wireNum (n i) (m i)) (fun i => Native.wire (j i) u v) := by
  have hu : ValueTime x (fun _ => Numbering.fin 3) (fun _ => u) := WordTime.fixed x _
  have hv : ValueTime x (fun _ => Numbering.fin 4) (fun _ => v) := WordTime.fixed x _
  have h4 : SizeTime x (fun _ => Numbering.fin 4) := WordTime.fixed x (marks 4)
  have hslot : SizeTime x (fun _ => (Numbering.fin 3).prod (Numbering.fin 4)) :=
    (SizeTime.fin (WordTime.fixed x (marks 3))).prod h4
  exact ((hj.pair (hu.pair hv h4) hslot).inr (SizeTime.fin hn)).inr SizeTime.bool

private theorem timeNetPorts (h : WordTime x (fun i => circuitWord (C i)))
    {j : ∀ i, Fin (m i)} (hj : ValueTime x (fun i => Numbering.fin (m i)) j) :
    PortTime x (fun i => wireNum (n i) (m i)) (fun i => Native.netPorts (C i) (j i)) := by
  have hn := circuitWord_inputCount_time h
  have hm := circuitWord_gateCount_time h
  have sz := wireSize hn hm
  have inputs : MapTime x (fun i => Numbering.fin (n i)) (fun i => wireNum (n i) (m i))
      (fun _ => Native.input) := by
    refine MapTime.build _ (SizeTime.fin hn) sz ?_
    intro J B _ y s a _env ha
    exact (ha.inl (f := fun a => gateNum (m (s a)))).inr SizeTime.bool
  have results : MapTime x (fun i => Numbering.fin (m i)) (fun i => wireNum (n i) (m i))
      (fun _ => Native.result) := by
    refine MapTime.build _ (SizeTime.fin hm) sz ?_
    intro J B _ y s a env ha
    exact timeWire (env.trans (hn.reindex s)) ha 2 3
  have constants (b : Bool) : ValueTime x (fun i => wireNum (n i) (m i))
      (fun _ => Sum.inl b) := by
    have hb : ValueTime x (fun _ => Numbering.bool) (fun _ => b) := WordTime.fixed x _
    exact hb.inl
  exact h.sourcePortsTime hj sz constants inputs results

private def muxPin (right : Bool) (w : Fin 4 → T) (p : Mux T) (k : Fin 4) : T :=
  if right then muxRight w p k else muxLeft w p k

private theorem timeMuxPin (hn : WordTime x (fun i => marks (n i)))
    {j : ∀ i, Fin (m i)} (hj : ValueTime x (fun i => Numbering.fin (m i)) j)
    {p : ∀ i, Ports (Wire (n i) (m i))} (hp : PortTime x (fun i => wireNum (n i) (m i)) p)
    (right : Bool) (u : Fin 3) (v : Fin 4) :
    ValueTime x (fun i => wireNum (n i) (m i))
      (fun i => muxPin right (wire (j i) u) (blockPins (wire (j i)) (p i) u) v) := by
  have hw (u : Fin 3) (v : Fin 4) := timeWire hn hj u v
  cases right <;> fin_cases u <;> fin_cases v
  · exact hp.right
  · exact hw 0 0
  · exact hp.right
  · exact hw 0 1
  · exact hp.right
  · exact hw 1 0
  · exact hp.right
  · exact hw 1 1
  · exact hp.left
  · exact hw 2 0
  · exact hp.left
  · exact hw 2 1
  · exact hp.right
  · exact hp.table false false
  · exact hp.table false true
  · exact hw 0 2
  · exact hp.right
  · exact hp.table true false
  · exact hp.table true true
  · exact hw 1 2
  · exact hp.left
  · exact hw 0 3
  · exact hw 1 3
  · exact hw 2 2

private theorem compilePin (h : WordTime x (fun i => circuitWord (C i))) (right : Bool) :
    MapTime x (fun i => gateNum (m i)) (fun i => wireNum (n i) (m i))
      (fun i (j, u, v) =>
        muxPin right (wire j u) (blockPins (wire j) (netPorts (C i) j) u) v) := by
  have hn := circuitWord_inputCount_time h
  have hm := circuitWord_gateCount_time h
  refine MapTime.build _ (gateSize hm) (wireSize hn hm) ?_
  intro J B _ y s g env arg
  let slotNum := (Numbering.fin 3).prod (Numbering.fin 4)
  have size : SizeTime y (fun _ => slotNum) :=
    WordTime.fixed y (marks slotNum.size)
  have hj : ValueTime y (fun a => Numbering.fin (m (s a))) (fun a => (g a).1) :=
    ValueTime.fst arg size
  have hv : ValueTime y (fun _ => slotNum) (fun a => (g a).2) :=
    ValueTime.snd arg size
  have p := timeNetPorts (env.trans (h.reindex s)) hj
  refine hv.toSymbol.finiteCases ?_
  intro u
  let t : {a : J // (g a).2 = u} → J := Subtype.val
  have sub := WordTime.self (fun a => y (t a))
  have hpin := timeMuxPin ((env.trans (hn.reindex s)).reindex t) (hj.pull t sub)
    (p.pull t sub) right u.1 u.2
  refine hpin.congr (fun _ => rfl) ?_
  intro a
  let address (v : Slot) := marks
    ((wireNum (n (s a.val)) (m (s a.val))).rank
      (muxPin right (wire (g a.val).1 v.1)
        (blockPins (wire (g a.val).1) (netPorts (C (s a.val)) (g a.val).1) v.1) v.2)).val
  exact congrArg address a.property.symm

/-- Build the table of left NAND input wires in polynomial time. -/
theorem WordTime.compileLeft (h : WordTime x (fun i => circuitWord (C i))) :
    MapTime x (fun i => gateNum (m i)) (fun i => wireNum (n i) (m i))
      (fun i => (Native.compile (C i)).left) :=
  compilePin h false

/-- Build the table of right NAND input wires in polynomial time. -/
theorem WordTime.compileRight (h : WordTime x (fun i => circuitWord (C i))) :
    MapTime x (fun i => gateNum (m i)) (fun i => wireNum (n i) (m i))
      (fun i => (Native.compile (C i)).right) :=
  compilePin h true

#print axioms WordTime.compileLeft
#print axioms WordTime.compileRight

end Andreev.Bit
