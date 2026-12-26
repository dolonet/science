import Grid.VerifierGates

/-!
A witness has one record per proposed rule, with two bit vectors on cells
and a bit matrix on ordered pairs of cells. Equal differences must have
equal bits. We use finite sets here to interpret records, independently of
the verifier. The verifier itself reads their bits directly.
-/
namespace Grid.Verifier
open Finset Certificate Succinct
variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G}

abbrev Pair (X : Finset G) := ↥X × ↥X
abbrev Field (X : Finset G) := ↥X ⊕ ↥X ⊕ Pair X
abbrev Record (X : Finset G) := Field X → Bool

def delta (p : Pair X) := p.1.val - p.2.val

def paint (b : ↥X → Bool) : Finset G :=
  (univ.filter (fun i => b i)).image Subtype.val

def shifts (w : Record X) : Finset G :=
  (univ.filter (fun p => w (.inr (.inr p)))).image delta

def readCode (w : Record X) : Code G :=
  (paint (fun i => w (.inl i)), paint (fun i => w (.inr (.inl i))), shifts w)

def writeCode (X : Finset G) (c : Code G) : Record X
  | .inl i => decide (i.val ∈ c.1)
  | .inr (.inl i) => decide (i.val ∈ c.2.1)
  | .inr (.inr p) => decide (delta p ∈ c.2.2)

theorem paint_sub (b : ↥X → Bool) : paint b ⊆ X := by
  intro u h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact i.property

theorem mem_paint (b : ↥X → Bool) (i : ↥X) : i.val ∈ paint b ↔ b i = true := by
  rw [paint,mem_image]
  constructor
  · rintro ⟨j,h,e⟩
    rw [← (show j = i from Subtype.ext e)]
    exact (mem_filter.mp h).2
  · exact fun h => ⟨_,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem mem_delta (v : G) : v ∈ displacements X ↔ ∃ p : Pair X, delta p = v := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp h
    exact ⟨(⟨a,(mem_product.mp hab).1⟩,⟨b,(mem_product.mp hab).2⟩),rfl⟩
  · rintro ⟨p,rfl⟩
    exact mem_image.mpr ⟨(p.1.val,p.2.val),mem_product.mpr ⟨p.1.property,p.2.property⟩,rfl⟩

theorem mem_shifts (w : Record X) (v : G) :
    v ∈ shifts w ↔ ∃ p : Pair X, w (.inr (.inr p)) = true ∧ delta p = v := by
  simp [shifts]

theorem fields_sub (w : Record X) :
    (readCode w).1 ∪ (readCode w).2.1 ⊆ X ∧ (readCode w).2.2 ⊆ displacements X := by
  refine ⟨union_subset (paint_sub _) (paint_sub _),?_⟩
  intro v hv
  obtain ⟨p,_,rfl⟩ := (mem_shifts w v).mp hv
  exact (mem_delta _).mpr ⟨p,rfl⟩

theorem paint_read {A : Finset G} (h : A ⊆ X) :
    paint (fun i : ↥X => decide (i.val ∈ A)) = A := by
  ext u
  by_cases hu : u ∈ X
  · exact (mem_paint _ ⟨u,hu⟩).trans (decide_eq_true_eq ..).to_iff
  · exact iff_of_false (fun p => hu (paint_sub _ p)) (fun p => hu (h p))

theorem read_write {full : Bool} {c : Code G} (h : Check X full c) :
    readCode (writeCode X c) = c := by
  obtain ⟨a,b⟩ := union_subset_iff.mp h.1
  refine Prod.ext (paint_read a) (Prod.ext (paint_read b) ?_)
  change shifts (writeCode X c) = c.2.2
  ext v
  rw [mem_shifts]
  simp only [writeCode,decide_eq_true_eq]
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact hp
  · intro hv
    obtain ⟨p,rfl⟩ := (mem_delta _).mp (h.2.1 hv)
    exact ⟨p,hv,rfl⟩

def Coherent (w : Record X) :=
  ∀ p : Pair X, w (.inr (.inr p)) = true ↔ delta p ∈ shifts w

theorem write_coherent {full : Bool} {c : Code G} (h : Check X full c) :
    Coherent (writeCode X c) := by
  intro p
  have e : shifts (writeCode X c) = c.2.2 := congrArg (fun z => z.2.2) (read_write h)
  simp [writeCode,e]

theorem coherent_iff (w : Record X) : Coherent w ↔ writeCode X (readCode w) = w := by
  constructor
  · intro h
    funext j
    rcases j with i|i|p
    · simp [writeCode,readCode,mem_paint]
    · simp [writeCode,readCode,mem_paint]
    · simp [writeCode,readCode,← h p]
  · intro h p
    have := congrFun h (.inr (.inr p))
    simp [writeCode,readCode] at this
    rw [← this,decide_eq_true_eq]

end Grid.Verifier
