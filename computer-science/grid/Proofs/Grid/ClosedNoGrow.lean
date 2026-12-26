import Grid.ClosedPrint

/-! Syntactic allocation checks for the closed arithmetic and print
macros. Only bootstrap and explicit allocation can grow the tapes. -/
namespace Grid.Closed
open Code
namespace Macro

@[simp] theorem rewind_noExtend (h : Head r) : (rewind h).noExtend = true := rfl
@[simp] theorem advance_noExtend (h : Head r) : (advance h).noExtend = true := rfl
@[simp] theorem move_noExtend (h : Head r) (d : Side) : (move h d).noExtend = true := rfl
@[simp] theorem put_noExtend (i : Fin r) (b : Bool) : (put i b).noExtend = true := rfl
@[simp] theorem emit_noExtend (b : Bool) : (emit (r:=r) b).noExtend = true := rfl
@[simp] theorem ifZero_noExtend (i : Fin r) (p q : Code r) :
    (ifZero i p q).noExtend = (p.noExtend && q.noExtend) := rfl
@[simp] theorem ifPred_noExtend (i : Fin r) (p q : Code r) :
    (ifPred i p q).noExtend = (p.noExtend && q.noExtend) := rfl
@[simp] theorem whilePred_noExtend (i : Fin r) (p : Code r) :
    (whilePred i p).noExtend = p.noExtend := rfl
@[simp] theorem erase_noExtend (i : Fin r) : (erase i).noExtend = true := rfl
@[simp] theorem copy_noExtend (h : Head r) (j : Fin r) : (copy h j).noExtend = true := rfl
@[simp] theorem copyLimited_noExtend (i j : Fin r) : (copyLimited i j).noExtend = true := rfl
@[simp] theorem copyShort_noExtend (i j : Fin r) : (copyShort i j).noExtend = true := rfl
@[simp] theorem setPred_noExtend (i : Fin r) (b : Bool) : (setPred i b).noExtend = true := rfl
@[simp] theorem addFrom_noExtend (i j k : Fin r) : (addFrom i j k).noExtend = true := rfl
@[simp] theorem subFrom_noExtend (i j k : Fin r) : (subFrom i j k).noExtend = true := rfl
@[simp] theorem le_noExtend (i j k l m : Fin r) : (Macro.le i j k l m).noExtend = true := rfl
@[simp] theorem eq_noExtend (i j k l m : Fin r) : (Macro.eq i j k l m).noExtend = true := rfl
@[simp] theorem lt_noExtend (i j k l m : Fin r) : (Macro.lt i j k l m).noExtend = true := rfl
@[simp] theorem whileBelow_noExtend (i j k l m : Fin r) (p : Code r) :
    (whileBelow i j k l m p).noExtend = p.noExtend := by simp [whileBelow,Code.noExtend,Atom.noExtend]
@[simp] theorem times_noExtend (i j k l m n : Fin r) : (times i j k l m n).noExtend = true := rfl
@[simp] theorem quotient_noExtend (i j k l m n a b c : Fin r) :
    (quotient i j k l m n a b c).noExtend = true := rfl
@[simp] theorem installBits_noExtend (i : Fin r) (l : List Bool) : (installBits i l).noExtend = true := by
  induction l <;> simp [installBits,Code.noExtend,Atom.noExtend, *]
@[simp] theorem install_noExtend (i : Fin r) (j : ℕ) : (install i j).noExtend = true := by
  simp [install,Code.noExtend,Atom.noExtend]
@[simp] theorem exponent_noExtend (i j k l m a b c : Fin r) :
    (exponent i j k l m a b c).noExtend = true := by simp [exponent,Code.noExtend,Atom.noExtend]
@[simp] theorem seekInputBy_noExtend (i j : Fin r) : (seekInputBy i j).noExtend = true := rfl
@[simp] theorem ruler_noExtend (i j : Fin r) : (ruler i j).noExtend = true := rfl
@[simp] theorem prefixBy_noExtend (i j : Fin r) : (prefixBy i j).noExtend = true := rfl
@[simp] theorem unaryFrom_noExtend (i j : Fin r) : (unaryFrom i j).noExtend = true := rfl
@[simp] theorem markWidth_noExtend (i j : Fin r) : (markWidth i j).noExtend = true := rfl
@[simp] theorem countRuler_noExtend (i j : Fin r) : (countRuler i j).noExtend = true := rfl

theorem commands_noExtend (l : List (Code r)) (h : ∀ a ∈ l, a.noExtend = true) : (commands l).noExtend = true := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp [commands,Code.noExtend,h a (List.mem_cons_self _ _),ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem mapped_noExtend (l : List α) (f : α → Code r) (h : ∀ a ∈ l, (f a).noExtend = true) :
    (commands (l.map f)).noExtend = true := by
  apply commands_noExtend
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h b hb

@[simp] theorem fixedBits_noExtend (l : List Bool) : (fixedBits (r:=r) l).noExtend = true :=
  mapped_noExtend _ _ (fun b _ => emit_noExtend b)

end Macro

namespace Print
open Macro Complexity.Stream

@[simp] theorem expression_noExtend (p : Workspace r) (f : Reg → Fin r) (e : Expr) (k : ℕ) (i : Fin r) :
    (expression p f e k i).noExtend = true := by
  induction e generalizing k i <;> simp [expression,Code.noExtend,Atom.noExtend, *]

@[simp] theorem side_noExtend (p : Workspace r) (f : Reg → Fin r) (tag : Bool) (l : List Expr) :
    (side p f tag l).noExtend = true := by
  simp only [side,Code.noExtend,Atom.noExtend,installBits_noExtend,emit_noExtend,install_noExtend,prefixBy_noExtend,Bool.true_and]
  apply mapped_noExtend
  intro e _
  change ((expression p f e 0 p.word).noExtend && (prefixBy p.word p.ruler).noExtend) = true
  rw [expression_noExtend,prefixBy_noExtend]
  rfl

@[simp] theorem row_noExtend (p : Workspace r) (f : Reg → Fin r) (b : Block) : (row p f b).noExtend = true := by
  change ((emit (r:=r) true).noExtend && ((side p f false b.pos).noExtend && (side p f true b.neg).noExtend)) = true
  rw [emit_noExtend,side_noExtend,side_noExtend]
  rfl

@[simp] theorem record_noExtend (p : Workspace r) (f : Reg → Fin r) (tag : Tag) :
    (record p f tag).noExtend = true := mapped_noExtend _ _ (fun _ _ => row_noExtend _ _ _)

@[simp] theorem recordCount_noExtend (c : Fin r) (tag : Tag) : (recordCount c tag).noExtend = true :=
  mapped_noExtend _ _ (fun _ _ => bumpFixed_noExtend _)

@[simp] theorem header_noExtend (p : Workspace r) (a b c d : Fin r) : (header p a b c d).noExtend = true := by
  simp [header,Code.noExtend,Atom.noExtend]

@[simp] theorem cells_noExtend (p : Workspace r) (a b c d e : Fin r) : (cells p a b c d e).noExtend = true := by
  simp [cells,Code.noExtend,Atom.noExtend]

@[simp] theorem headerBits_noExtend (p : Workspace r) (a b c d e f g h : Fin r) :
    (headerBits p a b c d e f g h).noExtend = true := by simp [headerBits,Code.noExtend,Atom.noExtend]

end Print
end Grid.Closed
