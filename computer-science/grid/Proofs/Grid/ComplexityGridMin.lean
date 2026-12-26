import Grid.ComplexityGridSAT
import Grid.ComplexityRowCover

/-! # Section 7.3. A table-to-table reduction on finite grids

The input DNF uses the same positive and negative supports as the grid
recognition tests. The map on accepted supports inserts the two endpoints
and translates every interior cell by one.
-/
namespace Grid.Complexity.Row
open Finset Succinct

variable {n : ℕ} {u : Point} {f : FunctionOn n} {g : Finset (Finset Point)}

def cube (t : Term n) : Cube :=
  ⟨support (fun i => decide (t i = some true)),
   support (fun i => decide (t i = some false))⟩

@[simp] theorem cube_pos (t : Term n) (i : Fin n) :
    idx i.val ∈ (cube t).pos ↔ t i = some true := by
  simp [cube]

@[simp] theorem cube_neg (t : Term n) (i : Fin n) :
    idx i.val ∈ (cube t).neg ↔ t i = some false := by
  simp [cube]

def Consistent (n : ℕ) (c : Cube) :=
  c.pos ⊆ cells n ∧ c.neg ⊆ cells n ∧ Disjoint c.pos c.neg

theorem cube_consistent (t : Term n) : Consistent n (cube t) := by
  refine ⟨support_sub _,support_sub _,disjoint_left.mpr ?_⟩
  intro u hp hn
  obtain ⟨i,rfl⟩ := cell_index (support_sub _ hp)
  rw [cube_pos] at hp
  rw [cube_neg,hp] at hn
  contradiction

theorem cube_iff (t : Term n) (x : Image n) :
    (cube t).holds (support x) ↔ Holds t x := by
  constructor
  · intro h i c e
    cases c with
    | true => exact (index_support _ _).mp (h.1 ((cube_pos _ _).mpr e))
    | false =>
      apply Bool.eq_false_iff.mpr
      exact fun he => disjoint_left.mp h.2 ((cube_neg _ _).mpr e)
        ((index_support _ _).mpr he)
  · intro hh
    constructor
    · intro u hu
      obtain ⟨i,rfl⟩ := cell_index ((cube_consistent t).1 hu)
      exact (index_support _ _).mpr (hh i _ ((cube_pos _ _).mp hu))
    · apply disjoint_left.mpr
      intro u hu he
      obtain ⟨i,rfl⟩ := cell_index ((cube_consistent t).2.1 hu)
      rw [index_support,hh i _ ((cube_neg _ _).mp hu)] at he
      contradiction

def readCube (n : ℕ) (c : Cube) : Term n :=
  fun i => if idx i.val ∈ c.pos then some true else if idx i.val ∈ c.neg then some false else none

theorem cube_read {c : Cube} (h : Consistent n c) : cube (readCube n c) = c := by
  have hp : (cube (readCube n c)).pos = c.pos := by
    ext u
    by_cases hu : u ∈ cells n
    · obtain ⟨i,rfl⟩ := cell_index hu
      rw [cube_pos,readCube]
      split <;> simp_all
    · exact iff_of_false (fun h => hu ((cube_consistent _).1 h)) (fun he => hu (h.1 he))
  have hn : (cube (readCube n c)).neg = c.neg := by
    ext u
    by_cases hu : u ∈ cells n
    · obtain ⟨i,rfl⟩ := cell_index hu
      rw [cube_neg,readCube]
      by_cases hi : idx i.val ∈ c.pos
      · simp [hi,disjoint_left.mp h.2.2 hi]
      · simp [hi]
    · exact iff_of_false (fun h => hu ((cube_consistent _).2.1 h)) (fun he => hu (h.2.1 he))
  exact congrArg₂ Isolation.Term.mk hp hn

def GridDNF (n : ℕ) (g : Finset (Finset Point)) (k : ℕ) :=
  ∃ D : Finset Cube, D.card ≤ k ∧ Clean (cells n) D ∧ models (cells n) D = g

theorem dnf_equiv (f : FunctionOn n) (k : ℕ) :
    DNF f k ↔ GridDNF n (rowTable f) k := by
  classical
  constructor
  · rintro ⟨r,hr,t,ht⟩
    refine ⟨univ.image (fun i => cube (t i)),card_image_le.trans (by simpa using hr),?_,?_⟩
    · intro c hc
      obtain ⟨i,_,rfl⟩ := mem_image.mp hc
      exact cube_consistent _
    · symm
      apply (rowTable_ext (fun _ he => mem_powerset.mpr (mem_models.mp he).1)).mpr
      intro x
      rw [mem_models,and_iff_right (support_sub x),ht]
      constructor
      · rintro ⟨i,hi⟩
        exact ⟨_,mem_image_of_mem _ (mem_univ i),(cube_iff _ _).mpr hi⟩
      · rintro ⟨c,hc,hh⟩
        obtain ⟨i,_,rfl⟩ := mem_image.mp hc
        exact ⟨i,(cube_iff _ _).mp hh⟩
  · rintro ⟨D,hk,hc,he⟩
    let eqv := Fintype.equivFin (↥D)
    refine ⟨Fintype.card (↥D),by simpa using hk,fun i => readCube n (eqv.symm i).val,?_⟩
    intro x
    rw [← table_support f,← he,mem_models,and_iff_right (support_sub x)]
    have hi (c : ↥D) : Holds (readCube n c.val) x ↔ c.val.holds (support x) := by
      rw [← cube_iff,cube_read (hc _ c.property)]
    constructor
    · rintro ⟨c,hc,hh⟩
      refine ⟨eqv ⟨c,hc⟩,(hi _).mpr ?_⟩
      rw [eqv.symm_apply_apply]
      exact hh
    · rintro ⟨i,h⟩
      exact ⟨_,(eqv.symm i).property,(hi _).mp h⟩

def addEnds (n : ℕ) (E : Finset Point) :=
  insert (idx 0) (insert (idx (n+1)) (shift E (off 1)))

theorem support_surround (x : Image n) :
    support (surround true x) = addEnds n (support x) := by
  ext u
  rw [mem_support,addEnds,mem_insert,mem_insert]
  constructor
  · rintro ⟨i,hi,rfl⟩
    revert hi i
    apply allCells
    · exact fun _ => Or.inl rfl
    · exact fun _ => Or.inr (Or.inl rfl)
    · intro j hj
      have hh : x j = true := by simpa [surround] using hj
      exact Or.inr (Or.inr (mem_image.mpr ⟨_,(index_support _ _).mpr hh,by simp⟩))
  · rintro (rfl|rfl|h)
    · exact ⟨0,surround_left _ _,rfl⟩
    · exact ⟨Fin.last (n+1),surround_right _ _,rfl⟩
    · obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      obtain ⟨j,hj,rfl⟩ := mem_support.mp hv
      exact ⟨j.castSucc.succ,by simpa [surround] using hj,by simp⟩

theorem guarded_grid (f : FunctionOn n) :
    rowTable (guarded f) = (rowTable f).image (addEnds n) := by
  ext E
  constructor
  · intro he
    obtain ⟨x,⟨⟨hl,hr⟩,hx⟩,rfl⟩ := mem_rowTable.mp he
    have e : surround true (inside x) = x := by
      funext i
      exact allCells (P:=fun j => surround true (inside x) j = x j)
        (by simp [hl]) (by simp [hr]) (fun j => by simp [surround,inside]) i
    exact mem_image.mpr ⟨_,(table_support _ _).mpr hx,by rw [← support_surround,e]⟩
  · intro he
    obtain ⟨_,h,rfl⟩ := mem_image.mp he
    obtain ⟨x,hx,rfl⟩ := mem_rowTable.mp h
    exact mem_rowTable.mpr ⟨surround true x,by simp [guarded,bothEnds,hx],support_surround x⟩

theorem finite_grid_reduction (hg : g ⊆ (cells n).powerset) (k : ℕ) (full : Bool) :
    Certificate.Dictionary (cells (n+2)) full (g.image (addEnds n)) k ↔ GridDNF n g k := by
  let f : FunctionOn n := fun x => support x ∈ g
  have eq : rowTable f = g := (rowTable_ext hg).mpr (fun x => Iff.rfl)
  rw [← eq,← guarded_grid,finite_minDNF,dnf_equiv]

end Grid.Complexity.Row

