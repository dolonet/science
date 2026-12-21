import OddClock
import ReflectionList

namespace Andreev.OddPack

open Andreev.Bit Andreev.Two.Affine

universe u

variable {I : Type u} {A B : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}
  {s d p : I → ℕ} {g : ∀ i, Layout (F i) (p i) (s i) (d i)}

def unitIndex : Numbering Unit := Numbering.ofEquiv finOneEquiv

theorem unitSize (x : I → List A) : SizeTime x (fun _ => unitIndex) :=
  WordTime.fixed x (marks 1)

theorem place_cases [Fintype B] (t : LayoutTime x s d) {a : ∀ i, Place (s i) (d i)}
    (arg : ValueTime x (fun i => places (s i) (d i)) a)
    (y : ∀ i, Place (s i) (d i) → List B)
    (input : ∀ (J : Type u) (g : J → I) (j : ∀ z, Fin (s (g z))),
      ValueTime (x ∘ g) (fun z => Numbering.fin (s (g z))) j →
      WordTime (x ∘ g) (fun z => y (g z) (.inl (j z))))
    (site : ∀ (J : Type u) (g : J → I) (j : ∀ z, PackSite (d (g z))),
      ValueTime (x ∘ g) (fun z => siteNumber (d (g z))) j →
      WordTime (x ∘ g) (fun z => y (g z) (.inr (j z)))) :
    WordTime x (fun i => y i (a i)) := by
  let L := (i : I) × {b : Fin (s i) // a i = Sum.inl b}
  let R := (i : I) × {b : PackSite (d i) // a i = Sum.inr b}
  refine ValueTime.sumCases (f := fun i => siteNumber (d i)) (SizeTime.fin t.bound) arg ?_ ?_
  · intro j
    exact (input L Sigma.fst (fun z => z.2.val) j).congr (fun _ => rfl)
      (fun z => congrArg (y z.1) z.2.property.symm)
  · intro j
    exact (site R Sigma.fst (fun z => z.2.val) j).congr (fun _ => rfl)
      (fun z => congrArg (y z.1) z.2.property.symm)

theorem Clock.front (h : Clock x f g) :
    MatrixTime x (fun i => places (s i) (d i)) (fun _ => unitIndex) f
      (fun i => privateWeight (F := F i) (s := s i) (d := d i)) := by
  refine MatrixTime.build _ h.siteSize (unitSize x) h.ops.size ?_
  intro J B _ y r a b env ha _
  have c := h.pull r env
  refine place_cases c.layout ha
    (fun j z => marks ((f (r j)).rank (privateWeight z (b j))).val) ?_ ?_
  · intro K u _ _
    exact c.ops.zero.reindex u
  · intro K u _ _
    have slots := (c.layout.depth.div (WordTime.fixed y (marks 64))).add (WordTime.fixed y (marks 1))
    have weight := c.ops.pow (c.ops.add c.ops.one c.ops.one) ((WordTime.fixed y (marks 16)).mul slots)
    simpa only [one_add_one_eq_two] using weight.reindex u

theorem Clock.reflection [∀ i, CharP (F i) (p i)] (h : Clock x f g) :
    ReflectionList x (fun _ => unitIndex) f (fun i => mirror (g i).H) := by
  refine ReflectionList.build _ (unitSize x) h.ops.size ?_
  intro J B _ y r _ env _
  have c := h.pull r env
  have ops := c.ops
  have center : ValueTime y (fun j => f (r j))
      (fun j => 3 * (start (g (r j)).H : F (r j)) - 1) := by
    have base := (WordTime.fixed y (marks 128)).mul c.width
    have triple := ops.natCast ((WordTime.fixed y (marks 3)).mul base)
    simpa only [start, Nat.cast_mul, Nat.cast_ofNat] using ops.sub triple ops.one
  have odd (j : J) : (-1 : F (r j)) ≠ 1 := by
    intro eq
    apply (g (r j)).neg_two
    rw [← one_add_one_eq_two, neg_add, eq]
    simpa only [eq] using (show (-1 : F (r j)) + 1 = 0 by simp)
  refine ⟨(ops.neg ops.one).congr (fun _ => rfl) ?_, center.congr (fun _ => rfl) ?_,
    ops.zero.congr (fun _ => rfl) ?_⟩
  all_goals intro j; simp [mirror, slide, odd j]

#print axioms unitSize
#print axioms place_cases
#print axioms Clock.front
#print axioms Clock.reflection

end Andreev.OddPack
