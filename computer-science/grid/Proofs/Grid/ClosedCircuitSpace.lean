import Grid.ClosedCircuit
import Grid.ClosedFinite

/-! The full circuit controller uses the same fixed-block space proof
as the graph. The bounds apply before any gate result is available. -/
namespace Grid.Closed.Circuit
open Code Macro Print TimeCircuit CircuitRun Complexity.CookTableau Complexity.Stream
open Graph (Slot cp add sub mul div pow testEq testConst loop inc dec printer seq_closed loop_closed)

@[simp] theorem setup_noExtend (S c d : ℕ) : (setup S c d).noExtend = true := by
  simp [setup,add,sub,mul,pow,inc,dec,Code.noExtend,Atom.noExtend]

@[simp] theorem bodyAddress_noExtend (i j k l m : Slot) : (bodyAddress i j k l m).noExtend = true := by
  simp [bodyAddress,add,mul,inc,Code.noExtend,Atom.noExtend]

@[simp] theorem gate_noExtend (a b : Bool) (k : Fin 4) : (gate a b k).noExtend = true := Graph.deliver_noExtend ..

@[simp] theorem lastSlotWord_noExtend (i : Slot) : (lastSlotWord i).noExtend = true := by
  simp [lastSlotWord,dec,Code.noExtend,Atom.noExtend]

@[simp] theorem bodyFields_noExtend : bodyFields.noExtend = true := by
  simp [bodyFields,dec,Code.noExtend,Atom.noExtend]

@[simp] theorem tripleFields_noExtend : tripleFields.noExtend = true := by
  simp [tripleFields,dec,mul,Code.noExtend,Atom.noExtend]

@[simp] theorem previousRef_noExtend (i j k : Slot) : (previousRef i j k).noExtend = true := by
  unfold previousRef
  exact seq_closed (Graph.cp_noExtend ..) (seq_closed (decrement_noExtend _)
    (seq_closed (lastSlotWord_noExtend _) (bodyAddress_noExtend ..)))

@[simp] theorem absentRef_noExtend (i j : Slot) (b : ℕ) : (absentRef i j b).noExtend = true := by
  simp [absentRef,testConst,testEq,Code.noExtend,Atom.noExtend]

@[simp] theorem leftRef_noExtend (i j : Slot) (b : ℕ) : (leftRef i j b).noExtend = true := by
  unfold leftRef
  unfold dec
  rw [ifZero_noExtend,absentRef_noExtend,seq_closed (Graph.cp_noExtend ..)
    (seq_closed (decrement_noExtend _) (previousRef_noExtend ..))]
  rfl

@[simp] theorem rightRef_noExtend (i j : Slot) (b : ℕ) : (rightRef i j b).noExtend = true := by
  unfold rightRef
  apply seq_closed (Graph.cp_noExtend ..)
  apply seq_closed (bumpFixed_noExtend _)
  apply seq_closed (eq_noExtend ..)
  rw [ifPred_noExtend,absentRef_noExtend,previousRef_noExtend]
  rfl

@[simp] theorem transitionSymbol_noExtend {M : Complexity.CookTableau.Machine q a r} (D : Deterministic M) :
    (transitionSymbol D).noExtend = true := by
  apply mapped_noExtend
  intro i _
  simp [testConst,testEq,Code.noExtend,Atom.noExtend]

@[simp] theorem initialSymbol_noExtend (M : Complexity.CookTableau.Machine q a r) (enc : Bool → Fin a) :
    (initialSymbol M enc).noExtend = true := by
  simp [initialSymbol,Graph.sub,Code.noExtend,Atom.noExtend]

private theorem branch_noExtend {b : Test 96} {p q : Graph.Program}
    (hp : p.noExtend = true) (hq : q.noExtend = true) :
    (Code.branch b p q).noExtend = true := by change (p.noExtend && q.noExtend) = true; rw [hp,hq]; rfl

private theorem ifPred_closed (i : Slot) {p q : Graph.Program} (hp : p.noExtend = true) (hq : q.noExtend = true) :
    (ifPred i p q).noExtend = true := branch_noExtend hp hq

private theorem ifZero_closed (i : Slot) {p q : Graph.Program} (hp : p.noExtend = true) (hq : q.noExtend = true) :
    (ifZero i p q).noExtend = true := by rw [ifZero_noExtend,hp,hq]; rfl

@[simp] theorem bodyGate_noExtend {M : Complexity.CookTableau.Machine q a r} (D : Deterministic M)
    (enc : Bool → Fin a) (a b : Bool) : (bodyGate D enc a b).noExtend = true := by
  unfold bodyGate
  apply seq_closed bodyFields_noExtend
  apply ifZero_closed
  · apply seq_closed (initialSymbol_noExtend ..)
    exact seq_closed (eq_noExtend ..) (ifPred_closed _ (gate_noExtend ..) (gate_noExtend ..))
  · apply ifZero_closed _ (gate_noExtend ..)
    apply seq_closed tripleFields_noExtend
    apply ifZero_closed
    · exact seq_closed (leftRef_noExtend ..) (seq_closed (previousRef_noExtend ..) (gate_noExtend ..))
    · apply seq_closed (eq_noExtend ..)
      apply ifPred_closed
      · apply seq_closed (transitionSymbol_noExtend D)
        apply seq_closed (eq_noExtend ..)
        apply ifPred_closed
        · exact seq_closed (Graph.cp_noExtend ..) (seq_closed (decrement_noExtend _)
            (seq_closed (rightRef_noExtend ..) (gate_noExtend ..)))
        · exact gate_noExtend ..
      · exact seq_closed (Graph.cp_noExtend ..) (seq_closed (decrement_noExtend _) (seq_closed
          (decrement_noExtend _) (seq_closed (decrement_noExtend _) (seq_closed
            (Graph.cp_noExtend ..) (seq_closed (decrement_noExtend _) (gate_noExtend ..))))))

@[simp] theorem finalGate_noExtend (M : Complexity.CookTableau.Machine q a r) (a b : Bool) :
    (finalGate M a b).noExtend = true := by
  unfold finalGate
  apply seq_closed (Graph.cp_noExtend ..)
  apply seq_closed (subFrom_noExtend ..)
  apply ifZero_closed _ (gate_noExtend ..)
  apply seq_closed (decrement_noExtend _)
  apply seq_closed (Graph.div_noExtend ..)
  apply seq_closed (Graph.cp_noExtend ..)
  apply seq_closed (decrement_noExtend _)
  apply seq_closed (erase_noExtend _)
  apply seq_closed _ (gate_noExtend ..)
  apply mapped_noExtend
  intro i _
  split
  · apply seq_closed
    · simp [testConst,testEq,Code.noExtend,Atom.noExtend]
    · exact ifPred_closed _ (seq_closed (lastSlotWord_noExtend _) (bodyAddress_noExtend ..)) rfl
  · rfl

@[simp] theorem atGate_noExtend {M : Complexity.CookTableau.Machine q a r} (D : Deterministic M)
    (enc : Bool → Fin a) (a b : Bool) : (atGate D enc a b).noExtend = true := by
  unfold atGate
  apply ifZero_closed _ (gate_noExtend ..)
  apply seq_closed (eq_noExtend ..)
  apply ifPred_closed _ (gate_noExtend ..)
  exact seq_closed (lt_noExtend ..) (ifPred_closed _ (bodyGate_noExtend ..) (finalGate_noExtend ..))

@[simp] theorem replay_noExtend {M : Complexity.CookTableau.Machine q a r} (D : Deterministic M)
    (enc : Bool → Fin a) (a b : Bool) : (replay D enc a b).noExtend = true := by
  unfold replay
  apply seq_closed (Graph.deliver_noExtend ..)
  apply seq_closed (erase_noExtend _)
  apply seq_closed (loop_closed _ _ _ _ (Graph.deliver_noExtend ..))
  apply seq_closed (Graph.deliver_noExtend ..)
  exact seq_closed (erase_noExtend _) (loop_closed _ _ _ _ (atGate_noExtend ..))

@[simp] theorem body_noExtend {q a r : ℕ} {L : List Bool → Prop} (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L)
    (polarity : Bool) : (body P polarity).noExtend = true := by
  unfold body
  apply seq_closed (setup_noExtend ..)
  apply seq_closed (replay_noExtend ..)
  apply seq_closed (Graph.cp_noExtend ..)
  apply seq_closed (addFrom_noExtend ..)
  apply seq_closed (bumpFixed_noExtend _)
  apply seq_closed (bumpFixed_noExtend _)
  apply seq_closed (bumpFixed_noExtend _)
  apply seq_closed (headerBits_noExtend ..)
  apply seq_closed (Graph.cp_noExtend ..)
  apply seq_closed (bumpFixed_noExtend _)
  apply seq_closed (bumpFixed_noExtend _)
  exact seq_closed (markWidth_noExtend ..) (replay_noExtend ..)

theorem space {q a r : ℕ} {L : List Bool → Prop} (P : PolynomialDecider (q:=q) (a:=a) (r:=r) L)
    (polarity : Bool) (input : List Bool) {out : List Bool} {u : State 96}
    (h : (program P polarity).compile.Path ⟨0,Store.start 96 input⟩ out u) :
    Grid.Closed.Machine.cells u.store ≤ 96*(max 1 (scale P)*(input.length+2).size+1) :=
  prepare_suffix_prefix 0 (scale P) input (body P polarity) (body_noExtend P polarity) h

end Grid.Closed.Circuit
