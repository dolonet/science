import ReadLabels
import GenerateRow

namespace Andreev.Bit

def rowStream (s : ReadSpec) (i : Fin s.n) : List Glyph :=
  ((rowPieces s.e (s.w.address i) (label s.w i) s.k).map request).bind requestCode

theorem generateRowStream : WordTime rowSource (fun r => rowStream r.1 r.2) := by
  let env (r : ReadRow) := r.1.params
  let idx (r : ReadRow) := marks r.2.val
  have data := WordTime.fst env idx
  have row := WordTime.snd env idx
  dsimp only [env, ReadSpec.params] at data
  have q := data.left.left
  have k := data.left.right.left
  have zero := data.right.left.left
  have add := data.right.left.right.left
  have mul := data.right.left.right.right
  have addr := data.right.right.left
  have u := WordTime.arrayEntry (fun r : ReadRow => r.1.addr) (fun r => r.2) addr q row
  let e (r : ReadRow) := r.1.e
  let point (r : ReadRow) := r.1.w.address r.2
  let y (r : ReadRow) := label r.1.w r.2
  have transition := WordTime.transitionCode e point q add mul u
  exact WordTime.generateRow e point y q k zero transition rowLabels

private theorem stream_script (s : ReadSpec) (l : List (Fin s.n)) :
    l.bind (rowStream s) = ((script s.e s.w l).map request).bind requestCode := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    unfold script at *
    rw [List.cons_bind, ih, List.cons_bind, List.map_append, List.append_bind]
    rfl

/-- Construct the entire auxiliary word from explicit field operations,
addresses, label rows and sizes. The coefficients have not been supplied. -/
theorem generateQueries :
    WordTime ReadSpec.params (fun s => s.queries.bind requestCode) := by
  have data := WordTime.self ReadSpec.params
  unfold ReadSpec.params at data
  have count := data.left.right.right
  refine (WordTime.revRangeBind rowStream count generateRowStream).congr (fun _ => rfl) ?_
  intro s
  exact stream_script s _

#print axioms generateRowStream
#print axioms generateQueries

end Andreev.Bit
