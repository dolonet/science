import Grid.ClosedCircuitLayoutBoot
import Grid.ClosedCircuitReplayState

/-! Read back the fixed signed printer for a single gate. Constant
records ignore the stale predecessor registers left by the sweep. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau Complexity.Guard Complexity.Stream
open Graph (Slot sendRows sendCount fields_value fields_data deliverySaved rowCount rawRows)

abbrev gateSaved : List Slot := fixedSlots ++ [17,20,23,56]

def keepGate (v u : Values 96) := ∀ j ∈ gateSaved, u j = v j

def kind {m : ℕ} : Gate m → Fin 4
  | .const false => 0
  | .const true => 1
  | .both _ _ => 2
  | .either _ _ => 3

def pair {m : ℕ} (g : Gate m) (v : Values 96) : Prop := match g with
  | .const _ => True
  | .both a b | .either a b => v 18 = a.val ∧ v 19 = b.val

def rawGate {m : ℕ} (p : Bool) (i : Fin m) (g : Gate m) (v : Values 96) : Record :=
  (.gate (!p) (kind g),load m 0 i.val (v 18) (v 19) 0)

theorem rawGate_exact {m : ℕ} (p : Bool) (i : Fin m) (g : Gate m) (v : Values 96) (h : pair g v) :
    rawRecord (rawGate p i g v) = rawRecord (gateRecord p i g) := by
  cases g with
  | const b => cases b <;> cases p <;> rfl
  | both a b => obtain ⟨hl,hr⟩ := h; simp [rawGate,kind,gateRecord,hl,hr]
  | either a b => obtain ⟨hl,hr⟩ := h; simp [rawGate,kind,gateRecord,hl,hr]

theorem rawGate_fits {m : ℕ} (p : Bool) (i : Fin m) (g : Gate m) (v : Values 96) (h : pair g v) :
    ∀ b ∈ code (rawGate p i g v).1, ∀ e ∈ b.pos ++ b.neg, e.eval (rawGate p i g v).2 < m+3 := by
  have hi := i.isLt
  cases g <;> rename_i b
  · cases b <;> cases p <;> simp [rawGate,kind,code,inside,stop,Expr.eval,load] <;> omega
  all_goals
    rename_i a
    have H₁ := a.isLt
    have H₂ := b.isLt
    obtain ⟨hl,hr⟩ := h
    cases p <;> simp [rawGate,kind,code,inside,stop,Expr.eval,load,hl,hr,or_assoc,or_imp,forall_and] <;> omega

theorem gate_emit_eval {m : ℕ} (bits : List Bool) (w k : ℕ) (v : Values 96)
    (hv : Fits v w) (emit polarity : Bool) (i : Fin m) (g : Gate m)
    (hm : v 10 = m) (hi : v 17 = i.val) (hz : v 14 = 0) (hp : pair g v)
    (hf40 : v 40 < 2) (hf92 : v 92 < 2)
    (bounds : emit = true → k ≤ w ∧ m+3 ≤ 2^w ∧ 4 ≤ 2^w ∧ v 56 = 2^k-1)
    (hcount : v 50+sendCount emit [gateRecord polarity i g] < 2^w) :
    ∃ z, Fits z w ∧ keepGate v z ∧ z 40 < 2 ∧ z 92 < 2 ∧
      z 50 = v 50+sendCount emit [gateRecord polarity i g] ∧
      Changes (gate emit polarity (kind g)) (.start bits) w v
        (sendRows emit k (m+3) [gateRecord polarity i g]) z := by
  let E := rawGate polarity i g v
  have hRecord := rawGate_exact polarity i g v hp
  have hRows : rowCount [E] = rowCount [gateRecord polarity i g] := by
    simp [rowCount,E,hRecord]
  have hC : emit = false → v 50+rowCount [E] < 2^w := by
    intro h
    simpa [sendCount,h,hRows] using hcount
  have hR : v ∘ fields 17 18 19 = E.2 := by
    change v ∘ Graph.fields 17 18 19 = E.2
    rw [fields_value v _ _ _ hz,hm,hi]
    rfl
  obtain ⟨z,hz',h50,hKeep,hE⟩ := Graph.deliver_changes (.start bits) w k (m+3) v hv emit
    (fields 17 18 19) (fields_data 17 18 19 (by decide) (by decide) (by decide)) E.1 E.2 hR
    (fun h => ⟨(bounds h).1,(bounds h).2.1,(bounds h).2.2.1,(bounds h).2.2.2,
      rawGate_fits polarity i g v hp⟩) hC
  have hP : ∀ j : Slot, j ∈ gateSaved → deliverySaved j := by decide
  refine ⟨z,hz',fun j hj => hKeep j (hP j hj),by rwa [hKeep 40 (by decide)],by rwa [hKeep 92 (by decide)],?_,?_⟩
  · simpa [sendCount,hRows] using h50
  · have H : sendRows emit k (m+3) [E] = sendRows emit k (m+3) [gateRecord polarity i g] := by
      simp [sendRows,rawRows,E,hRecord]
    rw [← H]
    exact hE

end Grid.Closed.Circuit
