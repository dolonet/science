import WatchGraph

namespace Andreev.Bit

open Andreev.Network Polynomial

variable {V E D K : Type} [DecidableEq V] [Field K]
  {H : Graph V E D} {k : ℕ}

def Passing (H : Graph V E D) (R : E → Bool → Prop) (f : V → ZMod 3) : Prop :=
  f (H.src H.anchor) = 0 ∧ f (H.dst H.anchor) = 1 ∧ ∀ j, R j (H.hit f j)

namespace GraphTable

variable (r : GraphTable (watchGraph H) K k)

def part (j : E) (b : Bool) : Set K :=
  {y | y ∈ r.marked (r.address (.inl j)) ∧ r.read (.inl j) y = b}

def menu (R : E → Bool → Prop) (x : K) : Set K :=
  {y | y ∈ r.marked x ∧ ∀ j, r.address (.inl j) = x → R j (r.read (.inl j) y)}

theorem parts_disjoint (j : E) : Disjoint (r.part j false) (r.part j true) := by
  apply Set.disjoint_left.mpr
  intro y h g
  exact Bool.false_ne_true (h.2.symm.trans g.2)

theorem menu_row (R : E → Bool → Prop) (j : E) (y : K) :
    y ∈ r.menu R (r.address (.inl j)) ↔ ∃ b, R j b ∧ y ∈ r.part j b := by
  constructor
  · intro h
    exact ⟨_,h.2 j rfl,h.1,rfl⟩
  · rintro ⟨b,hb,hm,eq⟩
    refine ⟨hm,?_⟩
    intro i hi
    have := Sum.inl.inj (r.address.injective hi)
    subst i
    rwa [eq]

theorem menu_other (R : E → Bool → Prop) {x : K} (h : ∀ j, r.address (.inl j) ≠ x) :
    r.menu R x = r.marked x := by
  ext y
  exact ⟨fun hy => hy.1,fun hy => ⟨hy,fun j e => (h j e).elim⟩⟩

def allColors {R : E → Bool → Prop} (f : {f // Passing H R f}) :
    {f // (watchGraph H).Passes f} :=
  ⟨f.val,f.property.1,f.property.2.1,fun _ => trivial⟩

def underlying {R : E → Bool → Prop}
    (P : {P : K[X] // P.natDegree ≤ k ∧ ∀ x, P.eval x ∈ r.menu R x}) :
    {P : K[X] // P.natDegree ≤ k ∧ ∀ x, P.eval x ∈ r.marked x} :=
  ⟨P.val,P.property.1,fun x => (P.property.2 x).1⟩

theorem watch_reads (f : {f // (watchGraph H).Passes f}) (j : E) :
    r.read (.inl j) ((r.encode f).val.eval (r.address (.inl j))) = H.hit f.val j :=
  r.reads f (.inl j)

/-- The same rows serve every choice of tests on the original edges. -/
noncomputable def forTests (R : E → Bool → Prop) : {f // Passing H R f} ≃
    {P : K[X] // P.natDegree ≤ k ∧ ∀ x, P.eval x ∈ r.menu R x} where
  toFun f := ⟨(r.encode (allColors f)).val,(r.encode (allColors f)).property.1,fun x =>
    ⟨(r.encode (allColors f)).property.2 x,by
      intro j hj
      subst x
      rw [watch_reads]
      exact f.property.2.2 j⟩⟩
  invFun P := by
    let f := r.encode.symm (r.underlying P)
    refine ⟨f,f.property.1,f.property.2.1,?_⟩
    intro j
    rw [← r.watch_reads f]
    dsimp only [f]
    rw [Equiv.apply_symm_apply]
    exact (P.property.2 _).2 j rfl
  left_inv f := by
    apply Subtype.ext
    have eq := congrArg Subtype.val (r.encode.symm_apply_apply (allColors f))
    exact eq
  right_inv P := by
    apply Subtype.ext
    have eq := congrArg Subtype.val (r.encode.apply_symm_apply (r.underlying P))
    exact eq

end GraphTable

#print axioms GraphTable.parts_disjoint
#print axioms GraphTable.menu_row
#print axioms GraphTable.menu_other
#print axioms GraphTable.watch_reads
#print axioms GraphTable.forTests

end Andreev.Bit
