import Grid.SuccinctCostLoops

/-!
# List operations used by the verifier

A cell is a tuple of integers. In coordinate comparisons the verifier
uses either zero or the difference of two input cells as displacement.
Count each coordinate subtraction, addition and equality separately.
The other operations are Boolean gates and traversals of explicit lists.
No atom tests a set relation or evaluates a search.
-/

namespace Grid.SuccinctCost
open Finset Succinct
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}

abbrev Point (ι : Type) := ι → ℤ

structure Data (B : ℕ) (X : Finset (Point ι)) (D : Finset (Term (Point ι))) : Prop where
  clean : Clean X D
  dim : Fintype.card ι ≤ B
  cells : X.card ≤ B
  terms : D.card ≤ B

variable {X A Y E : Finset (Point ι)} {D : Finset (Term (Point ι))}
variable {a : Term (Point ι)}

theorem Data.pos (c : Data B X D) (ha : a ∈ D) : a.pos.card ≤ B :=
  (card_le_card (c.clean _ ha).1).trans c.cells

theorem Data.neg (c : Data B X D) (ha : a ∈ D) : a.neg.card ≤ B :=
  (card_le_card (c.clean _ ha).2.1).trans c.cells

namespace Test
noncomputable section

def coordinate (B : ℕ) (a z b : ℤ) : Test B 1 (a+z=b) :=
  ⟨decide (a+z=b),3,by simp,by simp⟩

def samePoint (h : Fintype.card ι ≤ B) (a z b : Point ι) : Test B 3 (a+z=b) :=
  (all h (P:=fun i => a i + z i = b i) (fun i => coordinate B (a i) (z i) (b i))).same
    ⟨fun h => funext h,fun h i => congrFun h i⟩

def member (h : Fintype.card ι ≤ B) (he : E.card ≤ B) (a z : Point ι) :
    Test B 7 (a+z ∈ E) :=
  (someIn E he (P:=fun y => a+z=y) (fun y _ => samePoint h a z y)).same
    ⟨fun ⟨_,hy,e⟩ => e.symm ▸ hy,fun hy => ⟨_,hy,rfl⟩⟩

def contains (h : Fintype.card ι ≤ B) (ha : A.card ≤ B) (he : E.card ≤ B) (z : Point ι) :
    Test B 9 (shift A z ⊆ E) := by
  refine (every A ha (P:=fun a => a+z ∈ E) (fun a _ => member h he a z)).same ?_
  constructor
  · intro hm x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact hm a ha
  exact fun hs a hm => hs (shifted hm z)

def separated (h : Fintype.card ι ≤ B) (ha : A.card ≤ B) (he : E.card ≤ B) (z : Point ι) :
    Test B 10 (Disjoint (shift A z) E) := by
  refine (every A ha (P:=fun a => a+z ∉ E) (fun a _ => (member h he a z).flip)).same ?_
  constructor
  · intro hm
    apply disjoint_left.mpr
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact hm a ha
  exact fun hs a hm => disjoint_left.mp hs (shifted hm z)

def translated (h : Fintype.card ι ≤ B) (ha : A.card ≤ B) (he : E.card ≤ B) (z : Point ι) :
    Test B 10 (shift A z = E) := by
  refine ((contains h ha he z).both (every E he (P:=fun x => ∃ a ∈ A, a+z=x)
    (fun x _ => someIn A ha (P:=fun a => a+z=x) (fun a _ => samePoint h a z x)))).same ?_
  exact ⟨fun ⟨sub,rev⟩ => Subset.antisymm sub (fun x hx => mem_image.mpr (rev x hx)),
    fun e => by subst E; exact ⟨Subset.rfl,fun _ hx => mem_image.mp hx⟩⟩

def nonempty (ha : A.card ≤ B) : Test B 4 A.Nonempty :=
  (someIn A ha (P:=fun _ => True) (fun _ _ => yes B)).same
    ⟨fun ⟨a,h,_⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,h,trivial⟩⟩

def subset (h : Fintype.card ι ≤ B) (ha : A.card ≤ B) (he : E.card ≤ B) :
    Test B 9 (A ⊆ E) :=
  (contains h ha he 0).same (by rw [shift_zero])

def sameSet (h : Fintype.card ι ≤ B) (ha : A.card ≤ B) (he : E.card ≤ B) :
    Test B 10 (A = E) :=
  (translated h ha he 0).same (by rw [shift_zero])

def apart (h : Fintype.card ι ≤ B) (ha : A.card ≤ B) (he : E.card ≤ B) :
    Test B 10 (Disjoint A E) :=
  (separated h ha he 0).same (by rw [shift_zero])

def placement (h : Fintype.card ι ≤ B) (ha : A.card ≤ B) (hb : Y.card ≤ B)
    (he : E.card ≤ B) (z : Point ι) : Test B 11 (Matches A Y z E) :=
  ((contains h ha he z).both (separated h hb he z)).same Iff.rfl

def allows (c : Data B X D) (he : E.card ≤ B) : Test B 15 (accepts D E) :=
  someIn D c.terms (P:=fun t => t.holds E) (fun _ ht =>
    ((subset c.dim (c.pos ht) he).both (apart c.dim (c.neg ht) he)).same Iff.rfl)

def atPosition (c : Data B X D) (ha : A.card ≤ B) (hb : Y.card ≤ B) (z : Point ι) :
    Test B 15 (occurs D A Y z) :=
  ((someIn D c.terms (P:=fun t => shift A z = t.pos)
    (fun _ ht => translated c.dim ha (c.pos ht) z)).both
    (someIn D c.terms (P:=fun t => shift Y z = t.neg)
    (fun _ ht => translated c.dim hb (c.neg ht) z))).same Iff.rfl

variable {d : ℕ}

def forDisplacements (hx : X.card ≤ B) {P : Point ι → Prop}
    (f : ∀ z, Test B d (P z)) : Test B (d+4) (∀ z ∈ displacements X, P z) := by
  refine (every X hx (P:=fun x => ∀ y ∈ X, P (x-y))
    (fun x _ => every X hx (P:=fun y => P (x-y)) (fun y _ => f (x-y)))).same ?_
  constructor
  · intro h z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_disp.mp hz
    exact h x hx y hy
  exact fun h x hx y hy => h _ (mem_disp.mpr ⟨x,hx,y,hy,rfl⟩)

def someDisplacement (hx : X.card ≤ B) {P : Point ι → Prop}
    (f : ∀ z, Test B d (P z)) : Test B (d+8) (∃ z ∈ displacements X, P z) := by
  refine (someIn X hx (P:=fun x => ∃ y ∈ X, P (x-y))
    (fun x _ => someIn X hx (P:=fun y => P (x-y)) (fun y _ => f (x-y)))).same ?_
  constructor
  · exact fun ⟨x,hx,y,hy,h⟩ => ⟨_,mem_disp.mpr ⟨x,hx,y,hy,rfl⟩,h⟩
  rintro ⟨z,hz,h⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_disp.mp hz
  exact ⟨x,hx,y,hy,h⟩

end
end Test
end Grid.SuccinctCost

