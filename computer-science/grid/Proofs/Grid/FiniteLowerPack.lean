import Grid.FiniteLowerCopy
import Grid.FiniteLowerFour

/-! Pair construction consumes two complete mutually disjoint stacks
and leaves their bracketed concatenation on the destination. -/
namespace Grid.FiniteLower
open Block (Run sequence_run)
variable {k : ℕ}

namespace Block

def pack (i j dest tmp : Fin k) : Block k Unit :=
  (((push dest .closeTree).sequence (moveAll j tmp dest)).sequence
    (moveAll i tmp dest)).sequence (push dest .openTree)

theorem pack_run {i j dest tmp : Fin k} (hij : i ≠ j) (hid : i ≠ dest)
    (hjd : j ≠ dest) (hit : i ≠ tmp) (hjt : j ≠ tmp) (htd : tmp ≠ dest)
    (s : Ports k) (ht : s.stack tmp = []) :
    (pack i j dest tmp).Run (4*((s.stack i).length+(s.stack j).length)+6) s ()
      (((s.write j []).write i []).write dest (enclose (s.stack i++s.stack j)++s.stack dest)) := by
  let a := s.write dest (.closeTree::s.stack dest)
  have H : (push dest .closeTree).Run 1 s () a := push_run dest .closeTree s
  have ha : a.stack tmp = [] := (Ports.stack_write_other _ htd _).trans ht
  have hb : a.stack j = s.stack j := Ports.stack_write_other _ hjd _
  have K := moveAll_distinct hjt htd hjd a ha
  have hK : (a.write j []).write dest (a.stack j++a.stack dest) =
      (s.write j []).write dest (s.stack j++ .closeTree::s.stack dest) := by
    rw [hb]
    change ((s.write dest _).write j []).write dest (_ ++ (s.write dest _).stack dest) = _
    rw [Ports.stack_write_same,Ports.write_swap s hjd.symm,Ports.write_twice]
  rw [hK,hb] at K
  let b := (s.write j []).write dest (s.stack j++ .closeTree::s.stack dest)
  have bt : b.stack tmp = [] := by
    simpa only [b,Ports.stack_write_other _ htd,Ports.stack_write_other _ hjt.symm] using ht
  have bi : b.stack i = s.stack i := by
    simp only [b,Ports.stack_write_other _ hid,Ports.stack_write_other _ hij]
  have L := moveAll_distinct hit htd hid b bt
  have hL : (b.write i []).write dest (b.stack i++b.stack dest) =
      ((s.write j []).write i []).write dest (s.stack i++s.stack j++ .closeTree::s.stack dest) := by
    rw [bi]
    simp only [b,Ports.stack_write_same,Ports.write_swap (s.write j []) hid.symm,
      Ports.write_twice,List.append_assoc]
  rw [hL,bi] at L
  let c := ((s.write j []).write i []).write dest (s.stack i++s.stack j++ .closeTree::s.stack dest)
  have J := push_write dest .openTree c
  simp only [c,Ports.stack_write_same,Ports.write_twice] at J
  have T := sequence_run _ _ (sequence_run _ _ (sequence_run _ _ H K) L) J
  simpa only [pack,enclose,List.cons_append,List.append_assoc,List.singleton_append,
    show 4*((s.stack i).length+(s.stack j).length)+6 =
     1+(4*(s.stack j).length+2)+(4*(s.stack i).length+2)+1 by omega] using T

end Block

end Grid.FiniteLower
