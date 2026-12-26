import Grid.FiniteLoop
import Grid.BookTapeSpace

/-! Polynomial time for every program in the first-order algebra.
The time includes the cost of the value-producing interpreter. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

open BudgetRun

theorem arithmetic_size (op : Op) (a b : ℕ) :
    (op.act a b).size ≤ a.size+b.size+1 := by
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  cases op with
  | plus =>
    have ha' := ha.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ b.size))
    have hb' := hb.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ a.size))
    apply Nat.size_le.mpr
    simp only [pow_succ,Op.act]
    omega
  | times =>
    apply Nat.size_le.mpr
    rw [pow_succ,pow_add]
    exact (Nat.mul_lt_mul_of_le_of_lt ha.le hb (Nat.two_pow_pos _)).trans_le
      (Nat.le_mul_of_pos_right _ (by decide))
  | minus => exact (Nat.size_le_size (Nat.sub_le a b)).trans (by omega)
  | quot => exact (Nat.size_le_size (Nat.div_le_self a b)).trans (by omega)
  | rem => exact (Nat.size_le_size (Nat.mod_le a b)).trans (by omega)

theorem index_size (l : List α) (j : ℕ) : width (l.get? j) ≤ width l := by
  induction l generalizing j with
  | nil => exact le_rfl
  | cons a t ih =>
    rw [cons_width]
    cases j with
    | zero => exact Nat.le_add_right _ _
    | succ i => exact (ih i).trans (Nat.le_add_left ..)

theorem Code.runs {p : Code α β} (hs : p.safe) : Runs p.exec := by
  induction p with
  | pair p q hp hq => exact pairing _ _ (hp hs.1) (hq hs.2)
  | compose q p hq hp => exact sequence _ _ (hp hs.2) (hq hs.1)
  | choose p q r hp hq hr => exact choose_run _ _ _ (hp hs.1) (hq hs.2.1) (hr hs.2.2)
  | applyOpt p q hp hq => exact option_run _ _ (hp hs.1) (hq hs.2)
  | loop k d p hp => exact loop_run p k d hs.2 (hp hs.1)
  | ident => exact primitive id 0 (fun x => by simp; omega)
  | literal b => exact primitive (fun _ => b) (width b) (fun _ => Nat.le_add_left ..)
  | fst => exact primitive Prod.fst 0 (by rintro ⟨x,y⟩; rw [pair_width]; dsimp; omega)
  | snd => exact primitive Prod.snd 0 (by rintro ⟨x,y⟩; rw [pair_width]; dsimp; omega)
  | wrap => exact primitive some 1 (by intro x; rw [some_width]; omega)
  | @uncons τ W =>
    refine primitive (@Code.uncons τ W).eval 0 ?_
    intro x; cases x <;> simp only [Code.eval,none_width,nil_width,some_width,pair_width,cons_width] <;> omega
  | @cons τ W =>
    refine primitive (@Code.cons τ W).eval 1 ?_
    rintro ⟨a,t⟩; simp only [Code.eval,cons_width,pair_width]; omega
  | @index τ W =>
    refine primitive (@Code.index τ W).eval 0 ?_
    rintro ⟨l,i⟩; simp only [Code.eval,pair_width]
    have := index_size l i; omega
  | length =>
    refine primitive List.length 0 ?_
    intro l; rw [num_width]
    exact ((BookTape.size_le_nat _).trans (length_le l)).trans (by omega)
  | digits =>
    refine primitive BudgetVerify.checkedDigits 0 ?_
    intro x; simp [BudgetVerify.checkedDigits,BudgetVerify.binaryWidth_eq]
  | less => exact primitive Code.less.eval 1 (fun _ => by rw [bit_width]; omega)
  | readBit => exact primitive Code.readBit.eval 1 (fun _ => by rw [bit_width]; omega)
  | arithmetic op =>
    refine primitive (Code.arithmetic op).eval 1 ?_
    rintro ⟨a,b⟩
    simp only [Code.eval,pair_width,num_width]
    exact (arithmetic_size op a b).trans (by omega)

theorem Realized.polynomial {f : α → β} (h : Realized f) :
    ∃ p : Code α β, p.safe ∧ ∃ K d : ℕ, ∀ x, (p.exec x).1 = f x ∧
      width (f x)+(p.exec x).2 ≤ K*(width x+1)^d := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨_,⟨K,d,hK⟩,ht⟩ := Code.runs hp
  refine ⟨p,hp,K,d,fun x => ⟨p.exec_value x |>.trans (he x),?_⟩⟩
  rw [← he x,← p.exec_value x]
  exact (ht x _ le_rfl).trans (hK (width x) 0)

end Grid.FiniteProgram
