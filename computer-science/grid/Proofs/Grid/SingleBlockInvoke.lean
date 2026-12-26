import Grid.SingleBlockPairing

/-! The staged stream is decoded on two tracks. Afterward the generic
implementation runs with all its scratch tracks empty, and a final
read returns its Boolean in finite control. -/
namespace Grid.SingleBlock
open FiniteLower ApproxRun FiniteProgram
open Block (Run sequence_run)

def pairSlots (k : ℕ) : Fin 2 ↪ Fin (k+2) :=
  Fin.castLEEmb (by omega)

def prepare (k : ℕ) : Block (k+2) Unit := preparePair.embed (pairSlots k)

theorem prepare_run (k : ℕ) (x w : Bits) :
    (prepare k).Run (4*(x.length+w.length)+11) (before k x w) ()
      ⟨Head.readInput [],startStack k (.pair (.seq .bit) (.seq .bit)) (x,w),[]⟩ := by
  let g := pairSlots k
  let h := Head.readInput []
  let y := encode (.pair (.seq .bit) (.seq .bit)) (x,w)
  have he : Memory.Agrees g (pairBank h [] [] (stagedWord x w)).stack (initial k x w) := by
    intro i
    fin_cases i <;> rfl
  obtain ⟨z,H,hZ,hP⟩ := preparePair.embed_run g (preparePair_run x w h []) (initial k x w) he
  have E : z = Memory.write (fun _ => []) 0 y := by
    funext j
    by_cases hj : ∃ i, g i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [hZ]
      fin_cases i <;> rfl
    · have hJ (i : Fin 2) : g i ≠ j := fun e => hj ⟨i,e⟩
      have h₀ : j ≠ 0 := (hJ 0).symm
      have h₁ : j ≠ 1 := (hJ 1).symm
      rw [hP j hJ,on_other_track _ _ _ h₁,Memory.write_other _ h₀]
  subst z
  exact H

def answerFlag (x : Option Symbol) : Bool :=
  match x with | some .one => true | _ => false

def acceptBit (k : ℕ) : Block (k+2) Bool :=
  (Block.pop 1).sequence ((Block.pop 1).result answerFlag)

theorem acceptBit_run (k : ℕ) (b : Bool) (h : Head) (out : Bits) :
    (acceptBit k).Run 2 ⟨h,endStack k .bit b,out⟩ b
      ⟨h,Memory.write (fun _ => []) 1 [Symbol.closeTree],out⟩ := by
  let s : Ports (k+2) := ⟨h,endStack k .bit b,out⟩
  let t := s.write 1 [Symbol.digit b,Symbol.closeTree]
  have hS : s.stack 1 = [.openTree,Symbol.digit b,.closeTree] := by simp [s,endStack,encode,enclose]
  have H := Block.pop_write 1 s
  rw [hS] at H
  have J := Block.pop_write 1 t
  simp only [t,Ports.stack_write_same,List.head?_cons,List.tail_cons,Ports.write_twice] at J
  have G := Block.result_run _ answerFlag J
  have he : s.write 1 [Symbol.closeTree] = ⟨h,Memory.write (fun _ => []) 1 [Symbol.closeTree],out⟩ := by
    simp [s,endStack,Ports.write]
  rw [he] at G
  have T := sequence_run _ _ H G
  cases b <;> exact T

def controller {f : Bits × Bits → Bool} (p : Implementation f) : Block (p.extra+2) Bool :=
  ((prepare p.extra).sequence p.code).sequence (acceptBit p.extra)

theorem controller_run {f : Bits × Bits → Bool} (p : Implementation f) (x w : Bits) :
    ∃ n ≤ (p.factor*2^p.exponent+13)*(x.length+w.length+1)^(max 1 p.exponent),
      ∃ last : Ports (p.extra+2), (controller p).Run n (before p.extra x w) (f (x,w)) last := by
  let h := Head.readInput []
  obtain ⟨n,hn,H⟩ := p.runs (x,w) h []
  have A := prepare_run p.extra x w
  have B := acceptBit_run p.extra (f (x,w)) h []
  have T := sequence_run _ _ (sequence_run _ _ A H) B
  refine ⟨4*(x.length+w.length)+11+n+2,?_,_,T⟩
  let L := x.length+w.length+1
  have hL : 0 < L := by dsimp [L]; omega
  have h₀ : width (x,w)+1 ≤ 2*L := by simp only [pair_width,bits_width,L]; omega
  have h₁ : n ≤ (p.factor*2^p.exponent)*L^p.exponent := by
    have hh := Nat.mul_le_mul_left p.factor (Nat.pow_le_pow_left h₀ p.exponent)
    rw [mul_pow,← Nat.mul_assoc] at hh
    exact hn.trans hh
  have h₂ : n ≤ (p.factor*2^p.exponent)*L^(max 1 p.exponent) :=
    h₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_right ..)))
  have h₃ : L ≤ L^(max 1 p.exponent) := by
    simpa only [pow_one] using Nat.pow_le_pow_right hL (le_max_left 1 p.exponent)
  have h₄ : 4*(x.length+w.length)+13 ≤ 13*L := by dsimp [L]; omega
  have h₅ := h₄.trans (Nat.mul_le_mul_left 13 h₃)
  rw [Nat.add_mul]
  change _ ≤ (p.factor*2^p.exponent)*L^(max 1 p.exponent)+13*L^(max 1 p.exponent)
  omega

theorem compiled {f : Bits × Bits → Bool} (hf : Realized f) :
    ∃ (k : ℕ) (P : Block (k+2) Bool) (K d : ℕ), ∀ x w : Bits,
      ∃ n ≤ K*(x.length+w.length+1)^d, ∃ last : Ports (k+2),
        P.Run n (before k x w) (f (x,w)) last := by
  obtain ⟨p⟩ := implement hf
  exact ⟨p.extra,controller p,_,_,controller_run p⟩

end Grid.SingleBlock
