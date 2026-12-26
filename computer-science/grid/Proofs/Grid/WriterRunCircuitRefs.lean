import Grid.WriterRunALU
import Grid.RegLocalCircuitGate

/-! Pack references to locally addressed gates. The body products and
final offset are built by the shared ripple and product controllers. -/
namespace Grid.WriterRun.Circuit
open Grid.TimeCircuit Grid.CircuitRun Program

def packProgram {w : ℕ} (a b radix : Word w) : Program w (Option (Word w)) :=
  bindOption (save [b] (ALU.mul radix a)) (ALU.add b)

@[simp] theorem packProgram_value {w : ℕ} (a b radix : Word w) :
    (packProgram a b radix).value = packWord a b radix := by
  simp only [packProgram,packWord,value_bindOption,value_save,ALU.mul_value,ALU.add_value,Bind.bind]

theorem packProgram_within {w : ℕ} (a b radix : Word w) : Within (packProgram a b radix) (6*w+1) := by
  apply bindOption_within
  · apply widen (save_within [b] (ALU.mul_within radix a))
    simp
    omega
  · intro j _
    exact widen (ALU.add_within b j) (by omega)

def bodyWordProgram {S B T : ℕ} (w : ℕ) (t : Fin (T+1)) (p : Fin B)
    (a : Fin S) (k : Fin (slots S)) : Program w (Option (Word w)) :=
  let a' := RegLocal.word w a.val
  let k' := RegLocal.word w k.val
  bindOption (save [a',k'] (packProgram (RegLocal.word w t.val) (RegLocal.word w p.val) (RegLocal.word w B))) (fun j =>
    bindOption (save [k'] (packProgram j a' (RegLocal.word w S))) (fun l =>
      bindOption (packProgram l k' (RegLocal.word w (slots S))) (ALU.add (RegLocal.word w 2))))

@[simp] theorem bodyWordProgram_value {S B T w : ℕ} (t : Fin (T+1)) (p : Fin B)
    (a : Fin S) (k : Fin (slots S)) : (bodyWordProgram w t p a k).value = bodyWord w t p a k := by
  simp only [bodyWordProgram,bodyWord,value_bindOption,value_save,packProgram_value,RegLocal.word_eq,ALU.add_value,Bind.bind]

theorem bodyWordProgram_within {S B T w : ℕ} (t : Fin (T+1)) (p : Fin B)
    (a : Fin S) (k : Fin (slots S)) : Within (bodyWordProgram w t p a k) (8*w+1) := by
  apply bindOption_within
  · apply widen (save_within [_,_] (packProgram_within _ _ _))
    simp
    omega
  · intro j _
    apply bindOption_within
    · apply widen (save_within [_] (packProgram_within _ _ _))
      simp
      omega
    · intro l _
      apply bindOption_within (widen (packProgram_within l _ _) (by omega))
      exact fun _ _ => widen (ALU.add_within _ _) (by omega)

def finalProgram {S B T w : ℕ} (body : Word w) (j : Fin (B*S+1)) :
    Program w (Option (Fin (gateCount S B T))) :=
  let jw := RegLocal.word w j.val
  bindOption (save [jw] (ALU.add (RegLocal.word w 2) body)) (fun base =>
    bindOption (ALU.add base jw) (fun u => atomic (bank [u]) (fun _ => indexOfWord _ u)))

@[simp] theorem finalProgram_value {S B T w : ℕ} (body : Word w) (j : Fin (B*S+1)) :
    (finalProgram (S:=S) (B:=B) (T:=T) body j).value = RegLocal.Circuit.finalReference body j := by
  simp only [finalProgram,RegLocal.Circuit.finalReference,value_bindOption,value_save,ALU.add_value,
    Bind.bind,value_atomic]

theorem finalProgram_within {S B T w : ℕ} (body : Word w) (j : Fin (B*S+1)) :
    Within (finalProgram (S:=S) (B:=B) (T:=T) body j) (3*w+1) := by
  apply bindOption_within
  · apply widen (save_within [_] (ALU.add_within _ _))
    simp
    omega
  · intro b _
    apply bindOption_within (widen (ALU.add_within b _) (by omega))
    intro u _
    apply widen (atomic_within _ _)
    simp
    omega

def resolveProgram {S B T w : ℕ} (body : Word w) : Address S B T → Program w (Option (Fin (gateCount S B T)))
  | .inl b => .done (some (constId b))
  | .inr (.inl (t,p,a,k)) => bindOption (bodyWordProgram w t p a k) (fun u =>
    atomic (bank [u]) (fun _ => indexOfWord _ u))
  | .inr (.inr j) => finalProgram body j

theorem resolveProgram_value {S B T w : ℕ} (body : Word w) (addr : Address S B T)
    (hb : body.value = bodySize S B T) (hc : gateCount S B T+4 < 2^w) :
    (resolveProgram body addr).value = resolve w addr := by
  rcases addr with b | ⟨t,p,a,k⟩ | j
  · rfl
  · simp only [resolveProgram,resolve,value_bindOption,bodyWordProgram_value,value_atomic]
  · rw [resolveProgram,finalProgram_value,RegLocal.Circuit.finalReference_exact _ hb _ hc,resolve_correct _ hc]
    rfl

theorem resolveProgram_within {S B T w : ℕ} (body : Word w) (addr : Address S B T) :
    Within (resolveProgram body addr) (8*w+1) := by
  rcases addr with b | ⟨t,p,a,k⟩ | j
  · exact widen (done_within _) (Nat.zero_le _)
  · apply bindOption_within (bodyWordProgram_within _ _ _ _)
    intro u _
    apply widen (atomic_within _ _)
    simp
    omega
  · exact widen (finalProgram_within body j) (by omega)

end Grid.WriterRun.Circuit
