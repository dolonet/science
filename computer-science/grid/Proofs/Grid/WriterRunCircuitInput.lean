import Grid.WriterRunHeads
import Grid.WriterRunCircuitGate
import Grid.WriterRunCircuit

/-! Read an initial circuit cell by its checked offset into the binary
input. The input head returns after every such request. -/
namespace Grid.WriterRun.Circuit
open Grid.TimeCircuit Grid.CircuitRun Grid.Complexity.CookTableau Grid.Complexity.Guard
open Grid.Complexity.Stream Program
variable {q a r : ℕ} {M : Machine q a r}

def peekProgram (w T pos : ℕ) (bits : List Bool) : Program w (Option Bool) :=
  (ALU.sub (RegLocal.word w pos) (RegLocal.word w T)).thenDo (fun a =>
    match a with
    | none => .done none
    | some a => Heads.read a bits)

theorem peekProgram_value (w T pos : ℕ) (bits : List Bool) :
    (peekProgram w T pos bits).value = seekInput w T pos bits := by
  simp only [peekProgram,value_then,ALU.sub_value,RegLocal.word_eq,seekInput,Bind.bind]
  cases (Word.ofNat w pos).sub (Word.ofNat w T) with
  | none => rfl
  | some a => rw [Heads.read_value,Option.some_bind,readAt_correct a rfl bits]

theorem peekProgram_within (w T pos : ℕ) (bits : List Bool) :
    Within (peekProgram w T pos bits) (5*w+3) := by
  apply then_within
  · exact widen (ALU.sub_within _ _) (by omega)
  · split
    · exact widen (done_within _) (Nat.zero_le _)
    · exact Heads.read_within _ _

def initialProgram (_D : Deterministic M) (enc : Bool → Fin a) (bits : List Bool) (n T w : ℕ)
    (p : Fin (band n T)) : Program w (Fin (alphabetSize q a)) :=
  (save [RegLocal.word w p.val,RegLocal.word w T] (peekProgram w T p.val bits)).thenDo (fun b =>
    .done (cellIndex q a ((b.map enc).getD M.blank,if p.val = T then some M.start else none)))

theorem initialProgram_value (D : Deterministic M) (enc : Bool → Fin a) (bits : List Bool) (n T w : ℕ)
    (p : Fin (band n T)) : (initialProgram D enc bits n T w p).value = (Grid.CircuitRun.Deterministic.wordBandModel D enc bits n T w).initial p := by
  simp only [initialProgram,value_then,value_save,peekProgram_value]
  rfl

theorem initialProgram_within (D : Deterministic M) (enc : Bool → Fin a) (bits : List Bool) (n T w : ℕ)
    (p : Fin (band n T)) : Within (initialProgram D enc bits n T w p) (8*w+3) := by
  apply then_within
  · apply widen (save_within [_,_] (peekProgram_within w T p.val bits))
    simp
    omega
  · exact widen (done_within _) (Nat.zero_le _)

def nextProgram {S B T w m : ℕ} (C : LocalModel S B) (body : Word w) (p : Bool)
    (hm : m = gateCount S B T) (init : Fin B → Program w (Fin S)) (j : Fin m) :
    Program w (Option Record) :=
  let i := Fin.cast hm j
  let wi := RegLocal.word w i.val
  bindOption (save [wi] (addressProgram body i)) (fun addr =>
    bindOption (save (wi::(addressRegisters addr).map (RegLocal.word w)) (gateProgram C body init addr)) (fun g =>
      .done (some (gateRecord p i g))))

theorem nextProgram_value {S B T w m : ℕ} (C : LocalModel S B) (body : Word w) (p : Bool)
    (hm : m = gateCount S B T) (init : Fin B → Program w (Fin S)) (j : Fin m)
    (hi : ∀ p, (init p).value = C.initial p) (hb : body.value = bodySize S B T)
    (hS : 0 < S) (hB : 0 < B) (hc : gateCount S B T+4 < 2^w) :
    (nextProgram C body p hm init j).value = next C body p hm j := by
  simp only [nextProgram,next,value_bindOption,value_save,addressProgram_value _ _ hS hB hc,
    gateProgram_value _ _ _ _ hi hb hS hB hc,Bind.bind]
  rfl

theorem nextProgram_within {S B T w m : ℕ} (C : LocalModel S B) (body : Word w) (p : Bool)
    (hm : m = gateCount S B T) (init : Fin B → Program w (Fin S)) (j : Fin m)
    (hi : ∀ p, Within (init p) (8*w+3)) (hS : 0 < S) (hB : 0 < B) :
    Within (nextProgram C body p hm init j) (17*w+3) := by
  apply bindOption_within
  · apply widen (save_within [_] (addressProgram_within _ _))
    simp
    omega
  · intro addr _
    apply bindOption_within
    · apply widen (save_within _ (gateProgram_within C body init addr hi))
      have H := Nat.mul_le_mul_right w (address_registers_bound hS hB addr).1
      simp only [List.length_cons,List.length_map,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
      omega
    · exact fun _ _ => widen (done_within _) (Nat.zero_le _)

end Grid.WriterRun.Circuit
