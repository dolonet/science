import Grid.GraphRunEmit

/-! The command packet used by a register-machine driver. Its tag occupies
three bits and each address occupies one ordinary word. The same layout is
retained across preamble, graph testing and signed-bit output. -/
namespace Grid.LogGraph.Run
open Tape Complexity.Stream
variable {states alphabet : ℕ}

inductive CommandTag
  | header | start | guard | ends | edge

def CommandTag.number : CommandTag → Fin 8
  | .header => 0
  | .start => 1
  | .guard => 2
  | .ends => 3
  | .edge => 4

abbrev Packet (w : ℕ) := CommandTag × Word w × Word w

def encodeCommand {M : Machine states alphabet} {n : ℕ} (c : Command M n) :
    Packet (wordBits M n) :=
  match c with
  | .header => (.header,zero _,zero _)
  | .start => (.start,zero _,zero _)
  | .guard i => (.guard,⟨i.val,i.isLt.trans (scalar_fit M n _ (by simp))⟩,zero _)
  | .ends => (.ends,zero _,zero _)
  | .edge a b => (.edge,⟨a.val,a.isLt.trans (vertex_fit M n)⟩,⟨b.val,b.isLt.trans (vertex_fit M n)⟩)

def getGuard {M : Machine states alphabet} {n : ℕ}
    (L : Layout M n) (i : Word (wordBits M n)) : Option (Fin (vertexCount M n+2)) :=
  if h : less i L.guards.val = true then
    some ⟨i.val,by simpa only [L.guards.property] using (less_true ..).mp h⟩
  else none

def getVertex {M : Machine states alphabet} {n : ℕ}
    (L : Layout M n) (i : Word (wordBits M n)) : Option (Fin (vertexCount M n)) :=
  if h : less i L.vertices.val = true then
    some ⟨i.val,by simpa only [L.vertices.property] using (less_true ..).mp h⟩
  else none

private theorem getGuard_correct {M : Machine states alphabet} {n : ℕ}
    (L : Layout M n) (i : Fin (vertexCount M n+2)) :
    getGuard L ⟨i.val,i.isLt.trans (scalar_fit M n _ (by simp))⟩ = some i := by
  unfold getGuard
  rw [dif_pos ((less_true ..).mpr (by rw [L.guards.property]; exact i.isLt))]

private theorem getVertex_correct {M : Machine states alphabet} {n : ℕ}
    (L : Layout M n) (i : Fin (vertexCount M n)) :
    getVertex L ⟨i.val,i.isLt.trans (vertex_fit M n)⟩ = some i := by
  unfold getVertex
  rw [dif_pos ((less_true ..).mpr (by rw [L.vertices.property]; exact i.isLt))]

def decodeCommand (M : Machine states alphabet) (n : ℕ) (p : Packet (wordBits M n))
    (L : Layout M n) : Option (Command M n) :=
  match p.1 with
  | .header => some .header
  | .start => some .start
  | .guard => (getGuard L p.2.1).map Command.guard
  | .ends => some .ends
  | .edge => do
    let a ← getVertex L p.2.1
    let b ← getVertex L p.2.2
    pure (Command.edge a b)

theorem command_roundtrip {M : Machine states alphabet} {n : ℕ} (c : Command M n)
    (L : Layout M n) : decodeCommand M n (encodeCommand c) L = some c := by
  cases c <;> simp only [decodeCommand,encodeCommand,getGuard_correct,getVertex_correct] <;> rfl

def Layout.words {M : Machine states alphabet} {n : ℕ} (L : Layout M n) :
    List (Word (wordBits M n)) :=
  [L.inputEnd.val,L.inputSize.val,L.alphabetSize.val,L.workSizeWord.val,L.tapeRadix.val,
    L.workRadix.val,L.inputRadix.val,L.vertices.val,L.guards.val,L.cells.val]

@[simp] theorem Layout.words_length {M : Machine states alphabet} {n : ℕ} (L : Layout M n) :
    L.words.length = 10 := rfl

theorem words_data_length {w : ℕ} (l : List (Word w)) :
    (l.bind Word.digits).length = l.length*w := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_bind,List.length_append,Word.digits_length,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- At each dispatch the proof-erased layout consists of the ten stored
words. The packet holds only the current command. -/
structure Resident (M : Machine states alphabet) (n : ℕ) where
  layout : Layout M n
  packet : Packet (wordBits M n)

def Resident.payload {M : Machine states alphabet} {n : ℕ} (R : Resident M n) : List Bool :=
  lowDigits 3 R.packet.1.number.val ++
    ((R.packet.2.1 :: R.packet.2.2 :: R.layout.words).bind Word.digits)

theorem Resident.payload_length {M : Machine states alphabet} {n : ℕ} (R : Resident M n) :
    R.payload.length = 12*wordBits M n+3 := by
  rw [Resident.payload,List.length_append,lowDigits_length,words_data_length]
  simp only [List.length_cons,Layout.words_length]
  omega

def fire {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (R : Resident M x.length) (s : σ) : σ :=
  match decodeCommand M x.length R.packet R.layout with
  | none => s
  | some c => dispatch put M x ⟨R.layout,c⟩ s

theorem fire_correct {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (L : Layout M x.length) (c : Command M x.length) (s : σ) :
    fire put M x ⟨L,encodeCommand c⟩ s = dispatch put M x ⟨L,c⟩ s := by
  simp only [fire,command_roundtrip]

/-- The observer is only used to inspect the resident state at the
command boundary. The reduction runs this driver with the identity
observer and a separate write-only output sink. -/
def drive {σ : Type} (put : Put σ)
    (M : Machine states alphabet) (x : List Bool) (observe : σ → Resident M x.length → σ)
    (L : Layout M x.length) (s : σ) : σ :=
  let step := fun (s : σ) (c : Command M x.length) =>
    let R : Resident M x.length := ⟨L,encodeCommand c⟩
    fire put M x R (observe s R)
  let t := step s .header
  let t := step t .start
  let t := iterate (width_pos M x.length) L.guards (fun u i => step u (.guard i)) t
  let t := step t .ends
  iterate (width_pos M x.length) L.vertices
    (fun t a => iterate (width_pos M x.length) L.vertices
      (fun u b => step u (.edge a b)) t) t

theorem drive_value {σ : Type} (put : Put σ) (M : Machine states alphabet) (x : List Bool)
    (L : Layout M x.length) (s : σ) :
    drive put M x (fun s _ => s) L s = emitWith put M x L s := by
  simp only [drive,fire_correct,emitWith]

end Grid.LogGraph.Run
