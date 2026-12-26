import Grid.ClosedCircuitGateEmit
import Grid.ClosedCircuitGateRefs

/-! Compose the zero-output local arithmetic with the one gate record.
The state retained by a caller includes the literal-row count and the
entire fixed layout. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.Guard Complexity.Stream
open Graph (Slot sendRows sendCount)

abbrev liveSlots : List Slot := gateSaved ++ [50]
def kept (v u : Values 96) := ∀ j ∈ liveSlots, u j = v j

theorem kept.ofExcept {v u : Values 96} {touched : List Slot}
    (h : Except v u touched) (hn : ∀ j ∈ liveSlots, j ∉ touched) : kept v u :=
  fun j hj => h j (hn j hj)

theorem kept.before {v u z : Values 96} (h : kept v u) (g : keepGate u z) : keepGate v z :=
  fun j hj => (g j hj).trans (h j (List.mem_append.mpr (Or.inl hj)))

structure GateInput {m : ℕ} (emit polarity : Bool) (k w : ℕ)
    (i : Fin m) (g : Gate m) (v : Values 96) : Prop where
  fits : Fits v w
  gates : v 10 = m
  index : v 17 = i.val
  zero : v 14 = 0
  flag40 : v 40 < 2
  flag92 : v 92 < 2
  bounds : emit = true → k ≤ w ∧ m+3 ≤ 2^w ∧ 4 ≤ 2^w ∧ v 56 = 2^k-1
  count : v 50+sendCount emit [gateRecord polarity i g] < 2^w

def GateOutput {m : ℕ} (x : List Bool) (emit polarity : Bool) (k w : ℕ)
    (i : Fin m) (g : Gate m) (v : Values 96) (p : Graph.Program) : Prop :=
  ∃ z, Fits z w ∧ keepGate v z ∧ z 40 < 2 ∧ z 92 < 2 ∧
    z 50 = v 50+sendCount emit [gateRecord polarity i g] ∧
    Changes p (.start x) w v (sendRows emit k (m+3) [gateRecord polarity i g]) z

namespace GateInput
variable {m : ℕ} {emit polarity : Bool} {k w : ℕ} {i : Fin m} {g : Gate m}
variable {x : List Bool} {p q : Graph.Program} {v u : Values 96}

theorem carry (h : GateInput emit polarity k w i g v) (hu : Fits u w) (hk : kept v u)
    (h40 : u 40 < 2) (h92 : u 92 < 2) : GateInput emit polarity k w i g u := by
  refine ⟨hu,(hk 10 (by decide)).trans h.gates,(hk 17 (by decide)).trans h.index,
    (hk 14 (by decide)).trans h.zero,h40,h92,?_,?_⟩
  · intro hm
    simpa [hk 56 (by decide)] using h.bounds hm
  · simpa [hk 50 (by decide)] using h.count

theorem issue (h : GateInput emit polarity k w i g v) (hp : pair g v) :
    GateOutput x emit polarity k w i g v (gate emit polarity (kind g)) :=
  gate_emit_eval x w k v h.fits emit polarity i g h.gates h.index h.zero hp
    h.flag40 h.flag92 h.bounds h.count

end GateInput

namespace GateOutput
variable {m : ℕ} {emit polarity : Bool} {k w : ℕ} {i : Fin m} {g : Gate m}
variable {x : List Bool} {p q : Graph.Program} {v u : Values 96}

theorem prepend (he : Changes p (.start x) w v [] u) (hk : kept v u)
    (h : GateOutput x emit polarity k w i g u q) : GateOutput x emit polarity k w i g v (p ≫ₛ q) := by
  obtain ⟨z,hz,hK,h40,h92,hcount,hE⟩ := h
  exact ⟨z,hz,hk.before hK,h40,h92,by simpa [hk 50 (by decide)] using hcount,he.seq hE⟩

theorem zero_branch (hv : Fits v w) (j : Slot)
    (h : GateOutput x emit polarity k w i g v (if v j = 0 then p else q)) :
    GateOutput x emit polarity k w i g v (ifZero j p q) := by
  obtain ⟨z,hz,hK,h40,h92,hcount,hE⟩ := h
  exact ⟨z,hz,hK,h40,h92,hcount,ifZero_changes (.start x) w v hv j p q hE⟩

theorem bit_branch (hw : 0 < w) (j : Slot) (b : Bool) (hv : v j = b.toNat)
    (h : GateOutput x emit polarity k w i g v (if b then p else q)) :
    GateOutput x emit polarity k w i g v (ifPred j p q) := by
  obtain ⟨z,hz,hK,h40,h92,hcount,hE⟩ := h
  exact ⟨z,hz,hK,h40,h92,hcount,branch_flag (.start x) w v hw j b hv p q hE⟩

end GateOutput
end Grid.Closed.Circuit
