import Grid.FiniteLowerProjections

/-! List construction and decomposition operate directly on the
bracketed list representation. No index or numeric capacity is used. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State)
open Block (Run sequence_run state)

namespace Block

def peek {k : ℕ} (i : Fin k) : Block k (Option Symbol) where
  Label := Option Symbol
  labels := inferInstance
  entry := none
  next := fun q _ => match q with
    | none => .pop i (fun | none => .inr none | some x => .inl (some x))
    | some x => .push i x (.inr (some x))

theorem peek_cons {k : ℕ} (i : Fin k) (s : Ports k) (x : Symbol) (xs : List Symbol)
    (h : s.stack i = x::xs) :
    (peek i).Run 2 s (some x) s := by
  have H := (peek i).one_pop s none i (fun | none => .inr none | some x => .inl (some x)) rfl
  simp only [h,List.head?_cons,List.tail_cons] at H
  have G := (peek i).one_push (s.write i xs) (some x) i x (.inr (some x)) rfl
  simp only [Ports.stack_write_same,Ports.write_twice,← h,Ports.write_self] at G
  exact H.append G

end Block

open Block (pop push clear flip moveAll pop_write push_write put)

private def consCode : Block 4 Unit :=
  (((((((pop 0).sequence splitter.takeReverse).sequence (pop 0)).sequence (flip 0 3)).sequence
    (pop 3)).sequence (flip 3 1)).sequence (flip 2 1)).sequence (push 1 .openTree)

def Implementation.cons {α : Type} [a : Data α] : Implementation (fun x : α × List α => x.1::x.2) where
  extra := 2
  code := consCode
  factor := 5*coefficient (.pair a (.seq a))+11
  exponent := 1
  runs := by
    rintro ⟨x,ys⟩ h out
    rw [bank4_begin,bank4_end]
    let t := encode a x
    let r := ys.bind (encode a)
    let d := Symbol.closeTree
    let o := Symbol.openTree
    have H := pop_write 0 (bank4 h out (o::t++(o::r++[d,d])) [] [] [])
    simp only [bank4_read0,bank4_write0,List.head?_cons,List.tail_cons] at H
    obtain ⟨n,hn,I⟩ := splitter_reverse a h out x (o::r++[d,d]) []
    have J := pop_write 0 (bank4 h out (o::r++[d,d]) [] t.reverse [])
    simp only [bank4_read0,bank4_write0,List.head?_cons,List.tail_cons] at J
    have K := Block.flip_run (i:=0) (j:=3) (by decide) (bank4 h out (r++[d,d]) [] t.reverse [])
    simp only [bank4_read0,bank4_read3,bank4_write0,bank4_write3,List.append_nil,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.singleton_append,List.cons_append] at K
    have L := pop_write 3 (bank4 h out [] [] t.reverse (d::d::r.reverse))
    simp only [bank4_read3,bank4_write3,List.head?_cons,List.tail_cons] at L
    have M := Block.flip_run (i:=3) (j:=1) (by decide) (bank4 h out [] [] t.reverse (d::r.reverse))
    simp only [bank4_read1,bank4_read3,bank4_write1,bank4_write3,List.append_nil,List.reverse_cons,
      List.reverse_reverse] at M
    have N := Block.flip_run (i:=2) (j:=1) (by decide) (bank4 h out [] (r++[d]) t.reverse [])
    simp only [bank4_read1,bank4_read2,bank4_write1,bank4_write2,List.reverse_reverse,List.length_reverse] at N
    have P := push_write 1 o (bank4 h out [] (t++(r++[d])) [] [])
    simp only [bank4_read1,bank4_write1] at P
    have T := sequence_run _ _ (sequence_run _ _ (sequence_run _ _ (sequence_run _ _ (sequence_run _ _
      (sequence_run _ _ (sequence_run _ _ H I) J) K) L) M) N) P
    let q := 1+n+1+(2*(r++[d,d]).length+1)+1+(2*(d::r.reverse).length+1)+(2*t.length+1)+1
    refine ⟨q,?_,?_⟩
    · simp only [pow_one]
      apply linearClock (.pair a (.seq a)) (x,ys) 5 11
      change n ≤ 3*t.length at hn
      have hl : (encode (.pair a (.seq a)) (x,ys)).length = t.length+r.length+4 := by
        simp only [encode,enclose_length,List.length_append,t,r]
        omega
      simp only [q,hl,List.length_cons,List.length_append,List.length_reverse,List.length_nil]
      omega
    · simpa only [q,consCode,encode,enclose,List.bind,List.join_cons,List.map_cons,List.cons_append,
        List.append_assoc,List.singleton_append,List.nil_append,o,d,t,r] using T

end Grid.FiniteLower
