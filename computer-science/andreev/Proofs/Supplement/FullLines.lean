import BuildGrid

namespace Andreev.Bit

open DG285.Plane Andreev.Lines

/-- Keeping the entire plane requires only an image test and a complement selection. -/
theorem TowerTime.fullLines {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)} {t : ∀ i, Tower (F i) (K i)}
    {s k : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}
    (h : TowerTime x f z t) (sc : SchemeTime x f u)
    (cap : WordTime x (fun i => marks (k i)))
    (low : ∀ i, Fintype.card (F i)*(s i-1) ≤ k i)
    (gap : ∀ i, Fintype.card (F i)^2 ≤ Fintype.card (K i)-k i) :
    ∃ g : ∀ i, KeptGrid (t i) (u i) (k i),
      GridTime x f z g ∧ ∀ i, (g i).U = rows (t i) := by
  have point : MapTime x (fun i => (f i).prod (f i)) z (fun i => ⇑(addr (t i))) := by
    refine MapTime.build _ (h.base.prod h.base) h.field.size ?_
    intro J B _ y r a env arg
    have d := h.pull r env
    exact d.pt (arg.fst d.base) (arg.snd d.base)
  have keep : TestTime x z (fun i a => a ∈ rows (t i)) := by
    simpa only [rows,Finset.map_eq_image] using
      point.imageSet (h.base.prod h.base) h.field.size
  have count : WordTime x (fun i => marks (D (F i) (s i)+1)) :=
    (h.base.order.mul (sc.size.sub (WordTime.fixed x (marks 1)))).add (WordTime.fixed x (marks 1))
  obtain ⟨Z,zeros,disj,card⟩ := keep.selectZeros h.field.size cap count
    (fun i => Nat.succ_le_succ (low i)) (fun i => by
      have g := gap i
      have one := Fintype.card_pos (α := F i)
      have := pow_pos one 2
      simp only [rows,Finset.card_map,Finset.card_univ,Fintype.card_prod,← pow_two]
      omega)
  have valid (i : I) : GridRows (t i) (u i) (rows (t i)) := by
    refine ⟨Finset.Subset.refl _,?_,fun _ _ => Iff.rfl⟩
    intro a ha
    obtain ⟨l,r,rfl,_⟩ := (mem_selectedLines (t i) (u i) a).mp ha
    exact pt_mem (t i) l r
  exact ⟨fun i => ⟨_,Z i,valid i,disj i,by have := card i; omega⟩,
    ⟨h,sc,cap,keep,zeros⟩,fun _ => rfl⟩

#print axioms TowerTime.fullLines

end Andreev.Bit
