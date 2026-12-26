import Grid.ClosedArithmeticSequence
import Grid.ClosedCapacity

/-! Register layout for the polynomial-time tableau writer. Its clock
and all derived dimensions are computed from the actual input length. -/
namespace Grid.Closed.Circuit
open Code Macro Register TimeCircuit CircuitRun Complexity.CookTableau
open Graph (Slot Assign MainEq mathScratch)

abbrev time (c d n : ℕ) := clock c d n
abbrev cells (c d n : ℕ) := Complexity.CookTableau.band n (time c d n)
abbrev totalGates (S c d n : ℕ) := gateCount S (cells c d n) (time c d n)

def parameters (S c d : ℕ) : List Assign :=
  [.down 1,.down 1,.literal 4 S,.literal 5 (slots S),
    .copy 46 1,.up 46,.literal 47 d,.power 48 46 47,.literal 47 c,.times 2 47 48,
    .copy 3 2,.plus 3 2,.plus 3 1,.up 3,.times 6 4 5,.times 7 3 6,
    .copy 46 2,.up 46,.times 8 46 7,.copy 9 8,.up 9,.up 9,
    .times 10 3 4,.up 10,.plus 10 9,.copy 13 10,.down 13,
    .copy 12 10,.up 12,.up 12,.copy 11 12,.up 11,.literal 15 1,.literal 24 3]

def seed (n : ℕ) : Values 96 := Function.update (fun _ => 0) 1 (n+2)

structure Registers (S c d n : ℕ) (v : Values 96) : Prop where
  length : v 1 = n
  clock : v 2 = time c d n
  band : v 3 = cells c d n
  symbols : v 4 = S
  slotCount : v 5 = slots S
  stride : v 6 = S*slots S
  layer : v 7 = cells c d n * (S*slots S)
  body : v 8 = bodySize S (cells c d n) (time c d n)
  finals : v 9 = v 8+2
  gates : v 10 = totalGates S c d n
  cellCount : v 11 = totalGates S c d n+3
  guards : v 12 = totalGates S c d n+2
  final : v 13 = totalGates S c d n-1
  zero : v 14 = 0
  one : v 15 = 1
  radix : v 24 = 3

def InitialCounters (v : Values 96) := v 23 = 0 ∧ v 20 = 0 ∧ v 50 = 0 ∧ v 56 = 0 ∧ v 40 = 0 ∧ v 92 = 0

private theorem model_at (v : Values 96) (c : Assign) (j : Slot) :
    c.model v j = if j = c.target then c.value v else v j := by
  by_cases h : j = c.target
  · subst j; simp [Assign.model]
  · simp [Assign.model,h]

theorem setup_sequence (S c d : ℕ) :
    setup S c d = copyShort 0 1 ≫ₛ Assign.executable (parameters S c d) := rfl

theorem parameters_values (S c d n : ℕ) :
    Registers S c d n (Assign.values (parameters S c d) (seed n)) := by
  constructor <;> simp [parameters,Assign.values,model_at,Assign.target,Assign.value,seed,
    time,cells,totalGates,clock,Complexity.CookTableau.band,bodySize,gateCount,
    Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,two_mul] <;> omega

theorem parameters_counters (S c d n : ℕ) :
    InitialCounters (Assign.values (parameters S c d) (seed n)) := by
  simp [InitialCounters,parameters,Assign.values,model_at,Assign.target,Assign.value,seed]


theorem transfer_registers {S c d n : ℕ} {u v : Values 96}
    (H : MainEq u v) (hv : Registers S c d n v) : Registers S c d n u := by
  obtain ⟨hl,ht,hb,hs,hS,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h24⟩ := hv
  constructor <;> first
    | exact (H _ (by decide)).trans (by assumption)
    | exact (H 9 (by decide)).trans (h9.trans (congrArg (·+2) (H 8 (by decide)).symm))

theorem parameters_fit (S c d n w : ℕ) (hS : 0 < S)
    (hw : controlBound S c d n < 2^w) :
    Assign.fitsScript w (parameters S c d) (seed n) := by
  let T := time c d n
  let B := cells c d n
  let g := totalGates S c d n
  have hB : 0 < B := by simp [B,cells,Complexity.CookTableau.band]
  have H := clock_registers S c d n hS d le_rfl
  have hL (a : ℕ) (ha : a ∈ [S, B, T, T+1, B*S, B*S+1, slots S,
      S*slots S, B*(S*slots S), bodySize S B T, g, g+2, g+3, g+4]) : a < 2^w :=
    ((layout_words hS hB a ha).trans (control_gate_bound S c d n)).trans_lt hw
  have hN : n+1 < 2^w := (H _ (by simp)).trans_lt hw
  have hc : c < 2^w := (H _ (by simp)).trans_lt hw
  have hd : d < 2^w := (H _ (by simp)).trans_lt hw
  have hx : (n+1)^d < 2^w := (H _ (by simp)).trans_lt hw
  have htime := hL T (by simp)
  have htime₁ := hL (T+1) (by simp)
  have hband := hL B (by simp)
  have hS₀ := hL S (by simp)
  have hstride := hL (slots S) (by simp)
  have hblock := hL (S*slots S) (by simp)
  have hl := hL (B*(S*slots S)) (by simp)
  have hbody := hL (bodySize S B T) (by simp)
  have hlast := hL (B*S+1) (by simp)
  have hg := hL (g+4) (by simp)
  have hbody₂ : bodySize S B T+1+1 < 2^w := by
    apply lt_of_le_of_lt _ hg
    calc
      _ = 2+bodySize S B T := by omega
      _ ≤ 2+(bodySize S B T+(B*S+1)) := Nat.add_le_add_left (Nat.le_add_right _ _) _
      _ ≤ g+4 := Nat.le_add_right _ _
  have hbody₁ : bodySize S B T+1 < 2^w := (Nat.le_add_right _ 1).trans_lt hbody₂
  have hthree : 3 < 2^w := ((by decide : 3 ≤ 4).trans (Nat.le_add_left 4 g)).trans_lt hg
  have hpos : w ≠ 0 := by intro h; rw [h,pow_zero] at hthree; omega
  have hb : c*(n+1)^d+c*(n+1)^d+n+1 = B := by
    change c*(n+1)^d+c*(n+1)^d+n+1 = n+2*(c*(n+1)^d)+1
    omega
  simp [parameters,Assign.fitsScript,Assign.safe,Assign.addresses,mathScratch,
    model_at,Assign.target,Assign.value,seed,hb]
  clear hL H hb
  simp only [T,B,g,time,cells,totalGates,clock,Complexity.CookTableau.band,bodySize,gateCount,two_mul] at *
  repeat' constructor
  all_goals first | assumption | omega

end Grid.Closed.Circuit
