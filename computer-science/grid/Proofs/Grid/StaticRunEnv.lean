import Grid.StaticScript

/-! The interpreter stores cell and row environments as lists of
indices. Each binder prepends one address. Free-name lookup reads the
same list that is extended by the next binder. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b d B m t : ℕ}

structure Env (a b m t : ℕ) where
  cells : List (Fin m)
  terms : List (Fin t)
  cellsLength : cells.length = a
  termsLength : terms.length = b

namespace Env

def asSub (u : Env a b m t) : Sub a b m t :=
  ⟨fun i => u.cells.get (i.cast u.cellsLength.symm),
    fun j => u.terms.get (j.cast u.termsLength.symm)⟩

def ofSub (u : Sub a b m t) : Env a b m t :=
  ⟨List.ofFn u.x,List.ofFn u.y,List.length_ofFn _,List.length_ofFn _⟩

def empty : Env 0 0 m t := ⟨[],[],rfl,rfl⟩

def bindX (u : Env a b m t) (i : Fin m) : Env (a+1) b m t :=
  ⟨i::u.cells,u.terms,congrArg (·+1) u.cellsLength,u.termsLength⟩

def bindY (u : Env a b m t) (j : Fin t) : Env a (b+1) m t :=
  ⟨u.cells,j::u.terms,u.cellsLength,congrArg (·+1) u.termsLength⟩

@[simp] theorem ofSub_view (u : Sub a b m t) : (ofSub u).asSub = u := by
  cases u with
  | mk x y =>
    unfold ofSub asSub
    congr 1 <;> (funext j; simp only [List.get_ofFn]; rfl)

@[simp] theorem bindX_view (u : Env a b m t) (i : Fin m) :
    (u.bindX i).asSub = u.asSub.bindX i := by
  have hx : (fun j => (u.bindX i).asSub.x j) = (u.asSub.bindX i).x := by
    funext j
    cases j using Fin.cases <;> rfl
  exact congrArg (fun x => Sub.mk x u.asSub.y) hx

@[simp] theorem bindY_view (u : Env a b m t) (i : Fin t) :
    (u.bindY i).asSub = u.asSub.bindY i := by
  have hy : (fun j => (u.bindY i).asSub.y j) = (u.asSub.bindY i).y := by
    funext j
    cases j using Fin.cases <;> rfl
  exact congrArg (Sub.mk u.asSub.x) hy

/-- The order on the work list is newest name first in each sort. -/
def values (u : Env a b m t) := u.cells.map Fin.val ++ u.terms.map Fin.val

theorem values_length (u : Env a b m t) : u.values.length = a+b := by
  simp only [values,List.length_append,List.length_map,u.cellsLength,u.termsLength]

theorem values_lt (u : Env a b m t) (hm : m ≤ B) (ht : t ≤ B) : ∀ i ∈ u.values, i < B := by
  intro i hi
  rw [values,List.mem_append] at hi
  rcases hi with hi|hi
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact j.isLt.trans_le hm
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact j.isLt.trans_le ht

end Env

end Grid.Physical.Static
