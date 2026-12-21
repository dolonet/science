import SchemeTime
import ImageRows
import RoutePredicate

namespace Andreev.Bit

open DG285.Plane Andreev.Lines

theorem TowerTime.lines {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)} {t : ∀ i, Tower (F i) (K i)}
    {s : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}
    (h : TowerTime x f z t) (uTime : SchemeTime x f u) :
    TestTime x z (fun i a => a ∈ selectedLines (t i) (u i)) := by
  have count := SizeTime.fin uTime.size
  have left : MapTime x (fun i => (Numbering.fin (s i)).prod (f i)) z
      (fun i p => (t i).pt ((u i).A p.1) p.2) := by
    refine MapTime.build _ (count.prod h.base) h.field.size ?_
    intro J B _ y r p env arg
    have g := h.pull r env
    exact g.pt ((uTime.left.pull r env).apply g.base (arg.fst g.base))
      (arg.snd g.base)
  have right : MapTime x (fun i => (f i).prod (Numbering.fin (s i))) z
      (fun i p => (t i).pt p.1 ((u i).B p.2)) := by
    refine MapTime.build _ (h.base.prod count) h.field.size ?_
    intro J B _ y r p env arg
    have g := h.pull r env
    exact g.pt (arg.fst (count.pull r env))
      ((uTime.right.pull r env).apply g.base (arg.snd (count.pull r env)))
  have rows := left.imageSet (count.prod h.base) h.field.size
  have cols := right.imageSet (h.base.prod count) h.field.size
  refine TestTime.build _ h.field.size ?_
  intro J B _ y r a env arg
  refine (((rows.pull r env).apply arg).truthOr ((cols.pull r env).apply arg)).congr
    (fun _ => rfl) ?_
  intro j
  apply congrArg (fun p => [truthBit p])
  apply propext
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, mem_selectedLines]
  constructor
  · rintro (⟨row, b, eq⟩ | ⟨a', col, eq⟩)
    · exact ⟨_, b, eq.symm, Or.inl ⟨row, rfl⟩⟩
    · exact ⟨a', _, eq.symm, Or.inr ⟨col, rfl⟩⟩
  · rintro ⟨a', b, eq, ⟨row, rfl⟩ | ⟨col, rfl⟩⟩
    · exact Or.inl ⟨row, b, eq.symm⟩
    · exact Or.inr ⟨a', col, eq.symm⟩

#print axioms Andreev.Bit.TowerTime.lines

end Andreev.Bit
