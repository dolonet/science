import LayerTable
import LayerTime

namespace Andreev.Unroll

open Andreev.Bit

variable {I : Type*} {X C : Type} [Fintype X] {y : I → List X}
  {x : I → List Bool} {b d : ℕ} (r : LayerRule C d) (e : C ≃ Fin b)
  {L n T i : I → ℕ}

private theorem programTable_time
    (hx : WordTime y x) (hL : WordTime y (fun k => marks (L k)))
    (hn : WordTime y (fun k => marks (n k))) (hT : WordTime y (fun k => marks (T k)))
    (hi : WordTime y (fun k => marks (i k))) :
    WordTime y (fun k => [programTable r e (x k) (L k) (n k) (T k) (i k)]) := by
  classical
  have hb : 0 < b := Nat.zero_lt_of_lt (e (r.start none)).isLt
  let a (k : I) : Fin b :=
    ⟨symPos b (L k) (i k), Nat.mod_lt _ hb⟩
  have ha : WordTime y (fun k => [a k]) := finSymbol_time (symPos_time b hL hi)
  have ht := timePos_time b hL hi
  have hj := colPos_time b hL hi
  have inside := hj.lt ((hx.trans (WordTime.length x)).add hn)
  have seed := ((hx.lookup hj).two inside Prod.mk).two ha
    (fun p a => seedFunction r e p.1 p.2 a.val)
  have next := (zone_time d hj).two ha (fun z a => nextFunction r e z a.val)
  have hzero : WordTime y (fun k => [decide (timePos b (L k) (i k) = 0)]) := by
    simpa only [Nat.le_zero] using ht.le (WordTime.fixed y (marks 0))
  have row : WordTime y (fun k =>
      [rowTable r e (x k) (n k) (timePos b (L k) (i k))
        (colPos b (L k) (i k)) (symPos b (L k) (i k))]) := by
    refine (hzero.cond seed next).congr (fun _ => rfl) ?_
    intro k
    by_cases h : timePos b (L k) (i k) = 0 <;> simp [h, a, rowTable]
  have hrow := hi.lt (basePos_time b hL (hT.add (WordTime.fixed y (marks 1))))
  refine (hrow.cond row (WordTime.fixed y [lastFunction r e])).congr (fun _ => rfl) ?_
  intro k
  by_cases h : i k < basePos b (L k) (T k + 1) <;> simp [h, programTable]

theorem layerProgram_time
    (hx : WordTime y x) (hL : WordTime y (fun k => marks (L k)))
    (hn : WordTime y (fun k => marks (n k))) (hT : WordTime y (fun k => marks (T k))) :
    ProgramTime y (fun k => layerProgram r e (x k) (L k) (n k) (T k)) := by
  let K := (k : I) × Fin (basePos b (L k) (T k + 1) + 1)
  let env (k : K) := y k.1
  let pos (k : K) := marks k.2.val
  have old := WordTime.fst env pos
  have index := WordTime.snd env pos
  have hx' := old.trans (hx.reindex Sigma.fst)
  have hL' := old.trans (hL.reindex Sigma.fst)
  have hn' := old.trans (hn.reindex Sigma.fst)
  have hT' := old.trans (hT.reindex Sigma.fst)
  have one := WordTime.fixed y (marks 1)
  exact ⟨hn, (basePos_time b hL (hT.add one)).add one,
    programTable_time r e hx' hL' hn' hT' index,
    fun u => programPort_time u hL'
      (hx'.trans (WordTime.length (fun k : K => x k.1))) hn' hT' index⟩

#print axioms layerProgram_time

end Andreev.Unroll
