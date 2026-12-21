import FieldFold
import SymbolNumber

namespace Andreev.Bit

universe u

variable {I : Type u} {A S : Type} [Fintype A] [Fintype S] {x : I → List A}
  {V : I → Type} {e : ∀ i, Numbering (V i)} {w : I → List S}

/-- Process a computed word from right to left, storing one numbered value. -/
theorem ValueTime.foldRight (sz : SizeTime x e) (hw : WordTime x w)
    (v : ∀ i, List S → V i) (h0 : ValueTime x e (fun i => v i []))
    (step : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (b : J → S) (l : J → List S),
      WordTime y (fun j => x (s j)) → WordTime y (fun j => [b j]) →
      ValueTime y (fun j => e (s j)) (fun j => v (s j) (l j)) →
      ValueTime y (fun j => e (s j)) (fun j => v (s j) (b j :: l j))) :
    ValueTime x e (fun i => v i (w i)) := by
  let state := fun i r => marks ((e i).rank (v i ((w i).drop r))).val
  have count := hw.trans (WordTime.length w)
  have init : WordTime x (fun i => state i (w i).length) :=
    h0.congr (fun _ => rfl) (fun i => by simp [state])
  obtain ⟨q,hq⟩ := WordTime.size sz
  have bound (i : I) (r : ℕ) : (state i r).length ≤ q.eval (x i).length := by
    simpa [state, marks] using ((e i).rank (v i ((w i).drop r))).isLt.le.trans
      (by simpa [marks] using hq i)
  refine (WordTime.countdown state q count init (fun i r _ => bound i r) ?_).congr
    (fun _ => rfl) (fun i => by simp [state])
  let J := (i : I) × Fin (w i).length
  let r := fun j : J => j.2.val + 1
  let en := fun j : J => x j.1
  let payload := fun j : J => state j.1 (r j)
  let bit := fun j : J => (w j.1).get j.2
  let rest := fun j : J => (w j.1).drop (r j)
  have env := WordTime.env r en payload
  have ix := (WordTime.ticks r en payload).sub (WordTime.fixed _ (marks 1))
  have read := (env.trans (hw.reindex Sigma.fst)).fetch ix (y := bit)
    (fun j => List.get?_eq_get j.2.isLt)
  have acc := WordTime.acc r en payload
  refine (step J Sigma.fst bit rest env read acc).congr (fun _ => rfl) ?_
  intro j
  dsimp only [state, bit, rest, r]
  simp only [state, List.drop_eq_get_cons j.2.isLt, bit, rest, r]

#print axioms ValueTime.foldRight

end Andreev.Bit
