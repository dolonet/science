import Grid.FiniteLowerSites

/-! Move an entire stack or one tree while preserving symbol order.
The temporary stack and the tree depth stack return to empty. -/
namespace Grid.FiniteLower
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State)
variable {k : ℕ}

namespace Ports

@[simp] theorem stack_write_same (s : Ports k) (i : Fin k) (xs : List Symbol) :
    (s.write i xs).stack i = xs := Memory.write_same ..

theorem stack_write_other (s : Ports k) {i j : Fin k} (h : j ≠ i) (xs : List Symbol) :
    (s.write i xs).stack j = s.stack j := Memory.write_other _ h _

end Ports

namespace Block

def moveAll (src tmp dest : Fin k) : Block k Unit :=
  (flip src tmp).sequence (flip tmp dest)

theorem moveAll_run {src tmp dest : Fin k} (h₁ : src ≠ tmp) (h₂ : tmp ≠ dest)
    (s : Ports k) (h : s.stack tmp = []) :
    (moveAll src tmp dest).Run (4*(s.stack src).length+2) s ()
      ((s.write src []).write dest ((s.stack src)++(s.write src []).stack dest)) := by
  have H := flip_run h₁ s
  rw [h,List.append_nil] at H
  let t := (s.write src []).write tmp (s.stack src).reverse
  have G := flip_run h₂ t
  have eq1 : t.stack tmp = (s.stack src).reverse := by simp [t]
  have eq2 : t.stack dest = (s.write src []).stack dest := Ports.stack_write_other _ h₂.symm _
  rw [eq1,eq2,List.reverse_reverse,List.length_reverse,Ports.write_twice] at G
  have hh := sequence_run _ _ H G
  have sht : (s.write src []).stack tmp = [] := (Ports.stack_write_other _ h₁.symm _).trans h
  have e : ((s.write src []).write tmp []) = s.write src [] :=
    by simpa only [sht] using Ports.write_self (s.write src []) tmp
  rw [e] at hh
  rw [show 4*(s.stack src).length+2 = (2*(s.stack src).length+1)+(2*(s.stack src).length+1) by omega]
  exact hh

theorem moveAll_distinct {src tmp dest : Fin k} (h₁ : src ≠ tmp) (h₂ : tmp ≠ dest) (h₃ : src ≠ dest)
    (s : Ports k) (h : s.stack tmp = []) :
    (moveAll src tmp dest).Run (4*(s.stack src).length+2) s ()
      ((s.write src []).write dest ((s.stack src)++s.stack dest)) := by
  simpa only [Ports.stack_write_other _ h₃.symm] using moveAll_run h₁ h₂ s h

end Block

namespace TreeTracks

def take (r : TreeTracks k) (dest : Fin k) : Block k Unit :=
  r.takeReverse.sequence (Block.flip r.dest dest)

theorem take_run {α : Type} (r : TreeTracks k) (s : Ports k) (d : FiniteProgram.Data α)
    (x : α) (xs : List Symbol) {dest : Fin k} (hd : r.dest ≠ dest)
    (h : s.stack r.src = encode d x++xs) (hr : s.stack r.dest = []) (hdpth : s.stack r.depth = []) :
    ∃ n ≤ 5*(encode d x).length+1, (r.take dest).Run n s ()
      ((s.write r.src xs).write dest ((encode d x)++(s.write r.src xs).stack dest)) := by
  obtain ⟨n,hn,H⟩ := r.takeReverse_typed s d x xs []
  have he : r.bank s (encode d x++xs) [] [] = s := by simpa only [h,hr,hdpth] using r.bank_id s
  rw [he,List.append_nil] at H
  let t := r.bank s xs (encode d x).reverse []
  have G := Block.flip_run hd t
  have eq1 : t.stack r.dest = (encode d x).reverse := by simp [t]
  have eq2 : t.stack dest = (s.write r.src xs).stack dest := by
    have H' : (s.write r.src xs).write r.depth [] = s.write r.src xs := by
      nth_rw 1 [← hdpth]
      rw [← Ports.stack_write_other s r.src_depth.symm xs,Ports.write_self]
    change (((s.write r.src xs).write r.dest _).write r.depth []).stack dest = _
    rw [Ports.write_swap _ r.dest_depth,(Ports.stack_write_other _ hd.symm),H']
  rw [eq1,eq2,List.reverse_reverse,List.length_reverse] at G
  have eqt : t.write r.dest [] = s.write r.src xs := by
    change (r.bank s xs (encode d x).reverse []).write r.dest [] = _
    rw [dest_write,bank]
    have h₁ : (s.write r.src xs).write r.dest [] = s.write r.src xs := by
      nth_rw 1 [← hr]
      rw [← Ports.stack_write_other s r.src_dest.symm xs,Ports.write_self]
    have h₂ : (s.write r.src xs).write r.depth [] = s.write r.src xs := by
      nth_rw 1 [← hdpth]
      rw [← Ports.stack_write_other s r.src_depth.symm xs,Ports.write_self]
    rw [h₁,h₂]
  rw [eqt] at G
  exact ⟨_,by omega,Block.sequence_run _ _ H G⟩

end TreeTracks

end Grid.FiniteLower
