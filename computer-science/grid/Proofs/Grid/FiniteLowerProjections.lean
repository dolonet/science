import Grid.FiniteLowerFour

/-! Projections retain precisely one child tree of a serialized pair.
Optional wrapping adds two delimiters to the complete argument. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun
open Block (Run sequence_run)
variable {α β : Type} [a : Data α] [b : Data β]

theorem linearClock (d : Data α) (x : α) (rate overhead n : ℕ)
    (h : n ≤ rate*(encode d x).length+overhead) :
    n ≤ (rate*coefficient d+overhead)*(@width α d x+1) := by
  rw [Nat.add_mul,Nat.mul_assoc]
  have A := Nat.mul_le_mul_left rate (upper_length d x)
  have B := Nat.mul_le_mul_left overhead (show 1 ≤ @width α d x+1 by omega)
  simp only [Nat.mul_one] at B
  exact h.trans (Nat.add_le_add A B)

private def leftCode : Block 4 Unit :=
  ((Block.pop 0).sequence (splitter.take 1)).sequence (Block.clear 0)

def Implementation.left : Implementation (fun x : α × β => x.1) where
  extra := 2
  code := leftCode
  factor := 5*coefficient (.pair a b)+3
  exponent := 1
  runs := by
    rintro ⟨x,y⟩ h out
    rw [bank4_begin,bank4_end]
    let tx := encode a x
    let ty := encode b y
    have H := Block.pop_write 0 (bank4 h out (.openTree::(tx++ty++[.closeTree])) [] [] [])
    simp only [bank4_read0,bank4_write0,List.head?_cons,List.tail_cons,List.append_assoc] at H
    obtain ⟨n,hn,G⟩ := splitter_take a h out x (ty++[.closeTree]) []
    simp only [List.append_nil] at G
    have J := Block.clear_run 0 (bank4 h out (ty++[.closeTree]) tx [] [])
    simp only [bank4_read0,bank4_write0] at J
    have T := sequence_run _ _ (sequence_run _ _ H G) J
    refine ⟨1+n+((ty++[Symbol.closeTree]).length+1),?_,?_⟩
    · simp only [pow_one]
      apply linearClock (.pair a b) (x,y) 5 3
      simp only [encode,enclose_length,List.length_append,List.length_singleton]
      change _ ≤ 5*(tx.length+ty.length+2)+3
      change n ≤ 5*tx.length+1 at hn
      omega
    · simpa only [leftCode,encode,enclose,List.cons_append,List.append_assoc,tx,ty] using T

private def rightCode : Block 4 Unit :=
  ((((Block.pop 0).sequence splitter.takeReverse).sequence (Block.clear 2)).sequence
    (splitter.take 1)).sequence (Block.clear 0)

def Implementation.right : Implementation (fun x : α × β => x.2) where
  extra := 2
  code := rightCode
  factor := 5*coefficient (.pair a b)+4
  exponent := 1
  runs := by
    rintro ⟨x,y⟩ h out
    rw [bank4_begin,bank4_end]
    let tx := encode a x
    let ty := encode b y
    have H := Block.pop_write 0 (bank4 h out (.openTree::(tx++ty++[.closeTree])) [] [] [])
    simp only [bank4_read0,bank4_write0,List.head?_cons,List.tail_cons,List.append_assoc] at H
    obtain ⟨n,hn,G⟩ := splitter_reverse a h out x (ty++[.closeTree]) []
    have J := Block.clear_run 2 (bank4 h out (ty++[.closeTree]) [] tx.reverse [])
    simp only [bank4_read2,bank4_write2,List.length_reverse] at J
    obtain ⟨m,hm,K⟩ := splitter_take b h out y [.closeTree] []
    simp only [List.append_nil] at K
    have E := Block.clear_run 0 (bank4 h out [.closeTree] ty [] [])
    simp only [bank4_read0,bank4_write0] at E
    have T := sequence_run _ _ (sequence_run _ _ (sequence_run _ _ (sequence_run _ _ H G) J) K) E
    refine ⟨1+n+(tx.length+1)+m+([Symbol.closeTree].length+1),?_,?_⟩
    · simp only [pow_one]
      apply linearClock (.pair a b) (x,y) 5 4
      simp only [encode,enclose_length,List.length_append,List.length_singleton]
      change _ ≤ 5*(tx.length+ty.length+2)+4
      change n ≤ 3*tx.length at hn
      change m ≤ 5*ty.length+1 at hm
      omega
    · simpa only [rightCode,encode,enclose,List.cons_append,List.append_assoc,tx,ty] using T

private def wrapCode : Block 4 Unit :=
  ((Block.push 1 .closeTree).sequence (Block.moveAll 0 2 1)).sequence (Block.push 1 .openTree)

def Implementation.optional : Implementation (some (α:=α)) where
  extra := 2
  code := wrapCode
  factor := 4*coefficient a+4
  exponent := 1
  runs := by
    intro x h out
    rw [bank4_begin,bank4_end]
    let tx := encode a x
    have H := Block.push_write 1 .closeTree (bank4 h out tx [] [] [])
    simp only [bank4_read1,bank4_write1] at H
    have G := Block.moveAll_distinct (src:=0) (tmp:=2) (dest:=1) (by decide) (by decide) (by decide)
      (bank4 h out tx [.closeTree] [] []) rfl
    simp only [bank4_read0,bank4_read1,bank4_write0,bank4_write1] at G
    have J := Block.push_write 1 .openTree (bank4 h out [] (tx++[.closeTree]) [] [])
    simp only [bank4_read1,bank4_write1] at J
    have T := sequence_run _ _ (sequence_run _ _ H G) J
    refine ⟨1+(4*tx.length+2)+1,?_,?_⟩
    · simp only [pow_one]
      apply linearClock a x 4 4
      change 1+(4*tx.length+2)+1 ≤ 4*tx.length+4
      omega
    · exact T

end Grid.FiniteLower
