import Grid.FiniteLowerProjections
import Grid.FiniteLowerLists

/-! A Boolean command reads just the digit of a preceding encoded
Boolean, and keeps either of two complete child trees. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun
open Block (Run sequence_run state pop push clear flip moveAll pop_write push_write put)

namespace Block

def drop {k : ℕ} (i : Fin k) : ℕ → Block k Unit
  | 0 => pure ()
  | n+1 => (pop i).sequence (drop i n)

theorem drop_run {k : ℕ} (i : Fin k) (s : Ports k) (initial suffix : List Symbol)
    (h : s.stack i = initial++suffix) :
    (drop i initial.length).Run (initial.length+1) s () (s.write i suffix) := by
  induction initial generalizing s with
  | nil =>
    have H : s.stack i = suffix := h
    have he : s.write i suffix = s := by rw [← H]; exact Ports.write_self _ _
    rw [he]
    exact pure_run () s
  | cons a t ih =>
    have H := pop_write i s
    simp only [h,List.cons_append,List.head?_cons,List.tail_cons] at H
    have I := ih (s.write i (t++suffix)) (Ports.stack_write_same _ _ _)
    simpa only [drop,List.length_cons,Ports.write_twice,Nat.add_comm 1,Nat.succ_add] using
      sequence_run _ _ H I

end Block

private def pickLeft : Block 4 Unit := (splitter.take 1).sequence (clear 0)
private def pickRight : Block 4 Unit :=
  (((splitter.takeReverse.sequence (clear 2)).sequence (splitter.take 1)).sequence (clear 0))

private def selectTag (v : Option Symbol) : Unit ⊕ Unit :=
  match v with | some .one => .inl () | _ => .inr ()

def selectCode : Block 4 Bool :=
  ((Block.drop 0 2).sequence ((pop 0).result selectTag)).branch
    (((Block.drop 0 2).sequence pickLeft).result (fun _ => true))
    (((Block.drop 0 2).sequence pickRight).result (fun _ => false))

theorem select_run {α β : Type} [a : Data α] [d : Data β]
    (b : Bool) (x : α) (y : β) (h : Head) (out : List Bool) :
    ∃ n ≤ (5*coefficient (.pair .bit (.pair a d))+12)*(width (b,x,y)+1),
      selectCode.Run n ⟨h,startStack 2 (.pair .bit (.pair a d)) (b,x,y),out⟩ b
        (bank4 h out [] (if b then encode a x else encode d y) [] []) := by
    rw [bank4_begin]
    let tx := encode a x
    let ty := encode d y
    let tail := [Symbol.closeTree,Symbol.closeTree]
    let suffix := tx++ty++tail
    let a₀ := bank4 h out ([.openTree,.openTree,Symbol.digit b,.closeTree,.openTree]++suffix) [] [] []
    let a₁ := bank4 h out (Symbol.digit b::.closeTree::.openTree::suffix) [] [] []
    let a₂ := bank4 h out (.closeTree::.openTree::suffix) [] [] []
    have A := Block.drop_run 0 a₀ [.openTree,.openTree] (Symbol.digit b::.closeTree::.openTree::suffix) rfl
    change (Block.drop 0 2).Run 3 a₀ () (a₀.write 0 (Symbol.digit b::.closeTree::.openTree::suffix)) at A
    have A' : (Block.drop 0 2).Run 3 a₀ () a₁ := by simpa only [a₀,a₁,bank4_write0] using A
    have B := pop_write 0 a₁
    simp only [a₁,bank4_read0,bank4_write0,List.head?_cons,List.tail_cons] at B
    have B' := Block.result_run _ selectTag B
    have C := Block.drop_run 0 a₂ [.closeTree,.openTree] suffix rfl
    simp only [a₂,bank4_write0,List.length_cons,List.length_nil] at C
    have D := sequence_run _ _ A' B'
    have ha : a₀ = bank4 h out (encode (.pair .bit (.pair a d)) (b,x,y)) [] [] [] := by
      simp only [a₀,encode,enclose,suffix,tail,tx,ty,List.cons_append,List.append_assoc,List.singleton_append,List.nil_append]
    rw [ha] at D
    have hlen : (encode (.pair .bit (.pair a d)) (b,x,y)).length = tx.length+ty.length+7 := by
      simp only [encode,enclose_length,List.length_append,tx,ty,List.length_singleton]
      omega
    cases b with
    | true =>
      obtain ⟨n,hn,I⟩ := splitter_take a h out x (ty++tail) []
      simp only [List.append_nil] at I
      have I' : (splitter.take 1).Run n (bank4 h out suffix [] [] []) ()
          (bank4 h out (ty++tail) tx [] []) := by simpa only [suffix,List.append_assoc,tx] using I
      have J := Block.clear_run 0 (bank4 h out (ty++tail) tx [] [])
      simp only [bank4_read0,bank4_write0] at J
      have T := Block.branch_left _ (((Block.drop 0 2).sequence pickLeft).result (fun _ => true))
        (((Block.drop 0 2).sequence pickRight).result (fun _ => false)) D
        (Block.result_run _ (fun _ => true) (sequence_run _ _ C (sequence_run _ _ I' J)))
      refine ⟨7+(n+((ty++tail).length+1)),?_,?_⟩
      swap
      · convert T using 1
        simp [selectCode,tx,ty]
        omega
      apply linearClock (.pair .bit (.pair a d)) (true,x,y) 5 12
      change n ≤ 5*tx.length+1 at hn
      rw [hlen]
      simp only [List.length_append,tail,List.length_cons,List.length_nil]
      omega
    | false =>
      obtain ⟨n,hn,I⟩ := splitter_reverse a h out x (ty++tail) []
      have I' : splitter.takeReverse.Run n (bank4 h out suffix [] [] []) ()
          (bank4 h out (ty++tail) [] tx.reverse []) := by simpa only [suffix,List.append_assoc,tx] using I
      have J := Block.clear_run 2 (bank4 h out (ty++tail) [] tx.reverse [])
      simp only [bank4_read2,bank4_write2,List.length_reverse] at J
      obtain ⟨m,hm,K⟩ := splitter_take d h out y tail []
      simp only [List.append_nil] at K
      have L := Block.clear_run 0 (bank4 h out tail ty [] [])
      simp only [bank4_read0,bank4_write0] at L
      have T := Block.branch_right _ (((Block.drop 0 2).sequence pickLeft).result (fun _ => true))
        (((Block.drop 0 2).sequence pickRight).result (fun _ => false)) D
        (Block.result_run _ (fun _ => false) (sequence_run _ _ C (sequence_run _ _ (sequence_run _ _ (sequence_run _ _ I' J) K) L)))
      refine ⟨7+(n+(tx.length+1)+m+(tail.length+1)),?_,?_⟩
      swap
      · convert T using 1
        simp [selectCode,tx,ty]
        omega
      apply linearClock (.pair .bit (.pair a d)) (false,x,y) 5 12
      change n ≤ 3*tx.length at hn
      change m ≤ 5*ty.length+1 at hm
      rw [hlen]
      simp only [tail,List.length_cons,List.length_nil]
      omega

def Implementation.select {α : Type} [a : Data α] : Implementation (fun x : Bool × α × α =>
    if x.1 then x.2.1 else x.2.2) where
  extra := 2
  code := selectCode.result (fun _ => ())
  factor := 5*coefficient (.pair .bit (.pair a a))+12
  exponent := 1
  runs := by
    rintro ⟨b,x,y⟩ h out
    obtain ⟨n,hn,H⟩ := select_run b x y h out
    refine ⟨n,by simpa only [pow_one] using hn,?_⟩
    rw [bank4_end]
    cases b <;> exact Block.result_run _ (fun _ => ()) H

end Grid.FiniteLower
