import Grid.RowTransferModels

/-! Any bounded row directory supplies a well-formed framed input.
The construction preserves the order of cells and every occurrence. -/
namespace Grid.RowTransfer
open Finset Complexity.Row Complexity.Stream
open BudgetVerify (rowEmbedding)
open Succinct
open Isolation (Term)
variable {n B : ℕ}


open BookTape (RawRow bookTape bookRows)
open Physical Scan
open SuccinctCost (Raw Listing)

def column (i : Fin n) : Coord := address i.val

def signedCube (t : RawRow n) : Term Point :=
  ⟨(t.1.map (fun j => idx j.val)).toFinset,(t.2.map (fun j => idx j.val)).toFinset⟩

def rowFormula (rs : List (RawRow n)) := (rs.map signedCube).toFinset

theorem map_push (xs : List (Fin n)) :
    (xs.map column).toFinset =
    rowEmbedding.push 0 (xs.map (fun j => idx j.val)).toFinset := by
  ext x
  rw [rowEmbedding.mem_push,List.mem_toFinset,List.mem_map]
  have he (j : Fin n) : rowEmbedding.hom (idx j.val)+0 = column j := by rw [add_zero]; rfl
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩),he i⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    exact ⟨i,hi,(he i).symm⟩

def Sized (B : ℕ) (rs : List (RawRow n)) :=
  ∀ t ∈ rs, t.1.length ≤ B ∧ t.2.length ≤ B

variable {rs : List (RawRow n)}

def printed (h : Sized B rs) : List (Raw (Fin 1) B) := rs.attach.map fun z =>
  ⟨z.val.1.map column,z.val.2.map column,
    by simpa using (h _ z.property).1,by simpa using (h _ z.property).2⟩

theorem printed_length (h : Sized B rs) : (printed h).length = rs.length := by
  simp [printed]

theorem printed_record (h : Sized B rs) (i : Fin (printed h).length) (s : Side) :
    let t := rs.get (i.cast (printed_length h))
    projected ((printed h).get i) s =
      (match s with | .pos => t.1 | .neg => t.2).map column := by
  cases s <;> simp [printed,projected,List.get_map] <;> rfl

theorem formula_eq (h : Sized B rs) :
    SuccinctCost.input (printed h) = (rowFormula rs).image relabel := by
  ext u
  simp only [SuccinctCost.input,printed,rowFormula,mem_image,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨v,⟨t,_,rfl⟩,rfl⟩
    refine ⟨signedCube t.val,⟨t.val,t.property,rfl⟩,?_⟩
    simp [relabel,signedCube,Raw.term,map_push]
  · rintro ⟨v,⟨t,ht,rfl⟩,rfl⟩
    refine ⟨_,⟨⟨t,ht⟩,List.mem_attach ..,rfl⟩,?_⟩
    simp [relabel,signedCube,Raw.term,map_push]

theorem screen_card (n : ℕ) : (screen (side n)).card = n := by
  rw [← screen_eq,rowEmbedding.push_card,cells_card]

theorem inside (i : Fin n) : column i ∈ screen (side n) := by
  rw [← screen_eq,rowEmbedding.mem_push]
  exact ⟨idx i.val,idx_mem.mpr i.isLt,by rw [add_zero]; rfl⟩

def numbered (i : Fin (screen (side n)).card) : ↥(screen (side n)) :=
  ⟨column (i.cast (screen_card n)),inside _⟩

theorem complete (n : ℕ) : Function.Bijective (numbered (n:=n)) := by
  constructor
  · intro i j h
    apply Fin.ext
    have := congrFun (congrArg Subtype.val h) 0
    simp [numbered,column,address] at this
    exact this
  · rintro ⟨x,hx⟩
    rw [← screen_eq,rowEmbedding.mem_push] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    obtain ⟨i,rfl⟩ := cell_index hy
    refine ⟨i.cast (screen_card n).symm,Subtype.ext ?_⟩
    simp only [add_zero]; rfl

end Grid.RowTransfer
