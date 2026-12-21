import Specialize

/-! No prescribed location, decoding or uniqueness condition in the width. -/
namespace DG29.Literal
open DG29.Specialize Andreev.Projection Polynomial
open scoped Classical
noncomputable section

variable {I W K : Type} [Field K] {n s k H : ℕ}

abbrev Places (S : K → K → Cell I) (i : I) (b : Bool) :=
  {z : K × K // S z.1 z.2 = Cell.literal i b}

def Width (S : K → K → Cell I) (H : ℕ) :=
  ∀ i b, Nonempty (Places S i b ↪ Fin H)

theorem width_iff [Fintype K] (S : K → K → Cell I) :
    Width S H ↔ ∀ i b, Fintype.card (Places S i b) ≤ H := by
  constructor
  · intro h i b
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding (h i b).some
  · intro h i b
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    exact h i b

theorem single (c : DG285.Grid.Circuit n s) (e : (I ⊕ W) ≃ Fin n)
    (r : DG285.Plane.Result K c k) (i : I) (b : Bool) :
    ∃! z : K × K, build c e r z.1 z.2 = Cell.literal i b := by
  obtain ⟨g,marked,read⟩ := r.singleton (index e i)
  have pick : ∃ j, r.rep.address (index e j) = r.rep.address (index e i) := ⟨i,rfl⟩
  have hi : pick.choose = i := Sum.inl.inj (e.injective
    (r.rep.address.injective pick.choose_spec))
  refine ⟨(r.rep.address (index e i),g b),?_,?_⟩
  · have hm := (marked _).mpr ⟨b,rfl⟩
    simp only [build,if_pos hm,dif_pos pick,hi,read]
  · rintro ⟨x,y⟩ h
    change build c e r x y = _ at h
    unfold build at h
    split at h
    next hm =>
      split at h
      next he =>
        obtain ⟨h1,h2⟩ := Cell.literal.inj h
        have hx := he.choose_spec
        rw [h1] at hx h2
        subst x
        obtain ⟨b',rfl⟩ := (marked _).mp hm
        rw [read] at h2
        subst b'
        rfl
      next => contradiction
    next => contradiction

theorem build_width (c : DG285.Grid.Circuit n s) (e : (I ⊕ W) ≃ Fin n)
    (r : DG285.Plane.Result K c k) : Width (build c e r) 1 := by
  intro i b
  obtain ⟨z,_,unique⟩ := single c e r i b
  exact ⟨⟨fun _ => 0, fun x y _ => Subtype.ext
    ((unique _ x.property).trans (unique _ y.property).symm)⟩⟩

def Fits (S : K → K → Cell I) (x : I → Bool) (f : BoundedPolynomial K k) :=
  ∀ a, Cell.bit x (S a (f.val.eval a)) = true

variable (S : K → K → Cell I)

def Isolated [DecidableEq I] (x : I → Bool) (k : ℕ) :=
  ∀ i, ¬ ∃ f : BoundedPolynomial K k, Fits S (Function.update x i (!(x i))) f

theorem must_use [DecidableEq I] {x : I → Bool} {f : BoundedPolynomial K k}
    (iso : Isolated S x k) (hf : Fits S x f) (i : I) :
    ∃ a : K, S a (f.val.eval a) = .literal i (x i) := by
  by_contra! h
  apply iso i
  refine ⟨f,fun a => ?_⟩
  have ha := hf a
  cases he : S a (f.val.eval a) with
  | constant b => rw [he] at ha; exact ha
  | literal j b =>
    rw [he] at ha
    have hj := (decide_eq_true_iff _).mp ha
    by_cases hji : j = i
    · subst j
      exact (h a (by rw [he,hj])).elim
    · simpa only [Cell.bit, Function.update_noteq hji,decide_eq_true_eq] using hj

#print axioms single
#print axioms build_width
#print axioms must_use
end
end DG29.Literal
