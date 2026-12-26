import Grid.StaticMemoryVectors

/-! Read-only input scratch for an equality leaf and for directory
reference accesses. The raw guard's unary prefix is covered before
there is a parsed layout. -/
namespace Grid.Physical.Static.Memory
open Scan Direct Run Charge Succinct SuccinctCost
open Dispatch (bitsPerWord)
open ScanDigits (encode decode)
variable {d B m t : ℕ}
variable {n : Fin d → ℤ} {l : List (Raw (Fin d) B)}
variable {D : Tape (screen n) l} {F : Book D}

def referenceWords (F : Book D) (i : Fin l.length) (s : Side) (j : Fin (F.row i s).length)
    (out : ScanDigits.Access) :=
  [B,l.length,d,(screen n).card,ScanDigits.width (screen n).card,BookTape.referenceWidth B,
    i.val,j.val,(F.row i s).length,out.value,out.forward]

theorem reference_frame (P : Wire.Port F) (i : Fin l.length) (s : Side) (j : Fin (F.row i s).length)
    (out : ScanDigits.Access) (h : BookTape.readRef P.bits i.val s j.val = some out) :
    let x := referenceWords F i s j out
    let W := BookTape.wordBits P.bits.length
    (Grid.Scan.bitsOf W x).length ≤ BookTape.workspaceBits P.bits.length ∧
      Grid.Scan.readWords W (Grid.Scan.bitsOf W x) 11 = x := by
  have hw := (BookTape.reference_work_values F i s j out (P.valid ▸ h))
  have he : ∀ a ∈ referenceWords F i s j out, a ≤ P.bits.length+2 := by
    simpa only [P.valid,referenceWords] using hw
  obtain ⟨hl,hd⟩ := BookTape.pack_work_words (referenceWords F i s j out) []
    (by change 11 ≤ 20; decide) (by decide) he
  exact ⟨by simpa only [List.length_nil,Nat.add_zero] using hl,hd⟩

theorem coordinate_frame (P : Wire.Port F) (hn : ∀ i, 1 ≤ n i)
    (s t : Direct.Arg (screen n).card) (k : ℕ) (hk : s.length+t.length ≤ k)
    (a : Fin d) (r : Fin (screen n).card) (j q : ℕ) (hj : j ≤ ScanDigits.width (screen n).card) :
    ScanDigits.workspaceBits (N:=(screen n).card) (coords D) s t a r j q ≤
      Fetch.queryBits P.bits.length k := Fetch.registers hn P s t hk a r j q hj

theorem equality_frame (P : Wire.Port F) (hn : ∀ i, 1 ≤ n i)
    (s t : Direct.Arg (screen n).card) (k : ℕ) (hk : s.length+t.length ≤ k) :
    (Charge.query (feed P) s t).reads ≤ Fetch.queryMoves P.bits.length k ∧
    ∀ (a : Fin d) (r : Fin (screen n).card) (j q : ℕ), j ≤ ScanDigits.width (screen n).card →
      ScanDigits.workspaceBits (N:=(screen n).card) (coords D) s t a r j q ≤
        Fetch.queryBits P.bits.length k :=
  ⟨(true_input P).2.2 s t k hk,coordinate_frame P hn s t k hk⟩

theorem unary_prefix (r n cost : ℕ) (s : List Bool) :
    GuardRun.unaryAux (List.replicate r true ++ s) n cost = GuardRun.unaryAux s (n+r) (cost+r) := by
  induction r generalizing n cost with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ,List.cons_append,GuardRun.unaryAux,ih]
    rw [show n+1+r=n+(r+1) by omega,show cost+1+r=cost+(r+1) by omega]

def unaryFrame (M r : ℕ) (s : List Bool) :=
  Grid.Scan.bitsOf (BookTape.wordBits M) [r,r+s.length,s.length]

theorem unary_frame (bits s : List Bool) (r : ℕ) (h : bits = List.replicate r true++s) :
    let M := bits.length
    let frame := unaryFrame M r s
    frame.length ≤ BookTape.workspaceBits M ∧
      Grid.Scan.readWords (BookTape.wordBits M) frame 3 = [r,r+s.length,s.length] ∧
      GuardRun.unaryAux bits 0 0 = GuardRun.unaryAux s r r := by
  have hl : bits.length = r+s.length := by rw [h,List.length_append,List.length_replicate]
  have hf : ∀ x ∈ [r,r+s.length,s.length], x ≤ bits.length+2 := by
    intro x hx
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl|rfl|rfl <;> omega
  obtain ⟨hb,hd⟩ := BookTape.pack_work_words [r,r+s.length,s.length] []
    (M:=bits.length) (by change 3 ≤ 20; decide) (by decide) hf
  exact ⟨by simpa only [unaryFrame,List.length_nil,Nat.add_zero] using hb,hd,
    by simpa only [h,Nat.zero_add] using unary_prefix r 0 0 s⟩

end Grid.Physical.Static.Memory
