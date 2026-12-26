import Grid.FiniteLowerEncoding

/-! A bracketed value can be moved without knowing its Lean type.
Every interior is a forest of complete trees and individual digits. -/
namespace Grid.FiniteLower
open FiniteProgram

inductive Balanced : List Symbol → Prop
  | nil : Balanced []
  | digit (b : Bool) {xs : List Symbol} : Balanced xs → Balanced (Symbol.digit b::xs)
  | tree {xs ys : List Symbol} : Balanced xs → Balanced ys →
      Balanced (Symbol.openTree::xs++Symbol.closeTree::ys)

theorem Balanced.append {xs ys : List Symbol} (h : Balanced xs) (g : Balanced ys) : Balanced (xs++ys) := by
  induction h with
  | nil => exact g
  | digit b _ ih => exact .digit b ih
  | tree h _ _ ih2 => exact List.append_assoc .. ▸ Balanced.tree h ih2

theorem Balanced.enclose {xs : List Symbol} (h : Balanced xs) : Balanced (enclose xs) :=
  .tree h .nil

theorem Balanced.digits (s : List Bool) : Balanced (s.map Symbol.digit) := by
  induction s with
  | nil => exact .nil
  | cons a t ih => exact .digit a ih

theorem encode_tree {α : Type} (d : Data α) (x : α) : ∃ xs, Balanced xs ∧ encode d x = enclose xs := by
  induction d with
  | num => exact ⟨_,Balanced.digits _,rfl⟩
  | bit => exact ⟨_,.digit x .nil,rfl⟩
  | pair d e hd he =>
    obtain ⟨x,y⟩ := x
    obtain ⟨a,ha,ea⟩ := hd x
    obtain ⟨b,hb,eb⟩ := he y
    refine ⟨_,?_,rfl⟩
    rw [ea,eb]
    exact ha.enclose.append hb.enclose
  | seq d h =>
    refine ⟨_,?_,rfl⟩
    induction x with
    | nil => exact .nil
    | cons a t ih =>
      obtain ⟨w,hw,ew⟩ := h a
      change Balanced (encode d a ++ t.bind (encode d))
      rw [ew]
      exact hw.enclose.append ih
  | opt d h =>
    cases x with
    | none => exact ⟨_,.nil,rfl⟩
    | some x =>
      obtain ⟨a,ha,ea⟩ := h x
      exact ⟨encode d x,ea ▸ ha.enclose,rfl⟩

theorem encode_balanced {α : Type} (d : Data α) (x : α) : Balanced (encode d x) := by
  obtain ⟨s,h,rfl'⟩ := encode_tree d x
  rw [rfl']
  exact h.enclose

end Grid.FiniteLower
