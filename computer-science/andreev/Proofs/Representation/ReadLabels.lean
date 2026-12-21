import ReadEncoding

namespace Andreev.Bit

abbrev ReadRow := (s : ReadSpec) × Fin s.n

def rowSource (r : ReadRow) := wordPair r.1.params (marks r.2.val)

/-- Extract a complete label row from the flattened input matrix. -/
theorem rowLabels : WordTime rowSource
    (fun r => List.ofFn (fun j => label r.1.w r.2 (r.1.e j))) := by
  let env (r : ReadRow) := r.1.params
  let idx (r : ReadRow) := marks r.2.val
  have data := WordTime.fst env idx
  have row := WordTime.snd env idx
  dsimp only [env, ReadSpec.params] at data
  have width := data.left.left
  have field := data.right.right.right
  let J := (r : ReadRow) × Fin r.1.q
  let old (j : J) := rowSource j.1
  let next (j : J) := marks j.2.val
  let cell (j : J) := finProdFinEquiv (j.1.2,j.2)
  refine WordTime.tabulate (fun r j => label r.1.w r.2 (r.1.e j)) width ?_
  have outer := WordTime.fst old next
  have offset := outer.trans ((width.mul row).reindex (fun j : J => j.1))
  have pos := (WordTime.snd old next).add offset
  have bits := outer.trans (field.reindex (fun j : J => j.1))
  refine (WordTime.ofFn (fun j : J => j.1.1.tags) cell bits pos).congr
    (fun _ => rfl) ?_
  intro j
  simp only [cell, ReadSpec.tags, Equiv.symm_apply_apply]

#print axioms rowLabels

end Andreev.Bit
