import Grid.FiniteLowerSelect

/-! The loop controller inspects its tagged return packet on track 1
and puts the selected value on track 2. The tag remains in finite
control, independently of the shape of the selected value. -/
namespace Grid.FiniteLower
open FiniteProgram ApproxRun

def foldSelectorSites (k : ℕ) : Fin 4 ↪ Fin (k+5) :=
  ⟨fun i => ⟨i.val+1,by have := i.isLt; omega⟩,
    fun _ _ h => Fin.ext (by have H := congrArg Fin.val h; dsimp at H; omega)⟩

def foldSelector (k : ℕ) : Block (k+5) Bool := selectCode.embed (foldSelectorSites k)

theorem foldSelector_run {α β : Type} [a : Data α] [b : Data β] (k : ℕ)
    (flag : Bool) (x : α) (y : β) (h : Head) (out : List Bool) :
    ∃ n ≤ (5*coefficient (.pair .bit (.pair a b))+12)*(width (flag,x,y)+1),
      (foldSelector k).Run n ⟨h,single 1 (encode (.pair .bit (.pair a b)) (flag,x,y)),out⟩ flag
        ⟨h,single 2 (if flag then encode a x else encode b y),out⟩ := by
  obtain ⟨n,hn,H⟩ := select_run flag x y h out
  let g := foldSelectorSites k
  let pack := encode (.pair .bit (.pair a b)) (flag,x,y)
  let ans := if flag then encode a x else encode b y
  let u := single (k:=k+5) 1 pack
  let v := single (k:=k+5) 2 ans
  have ha : Memory.Agrees g (startStack 2 (.pair .bit (.pair a b)) (flag,x,y)) u := by
    intro i
    fin_cases i <;> rfl
  obtain ⟨m,hm,hA,hP⟩ := selectCode.embed_run g H u ha
  have he : m = v := by
    funext j
    by_cases hj : ∃ i, g i = j
    · obtain ⟨i,rfl⟩ := hj
      rw [hA]
      fin_cases i <;> rfl
    · have hJ (i : Fin 4) : g i ≠ j := fun eq => hj ⟨i,eq⟩
      have h1 : j ≠ 1 := (hJ 0).symm
      have h2 : j ≠ 2 := (hJ 1).symm
      rw [hP j hJ]
      exact (Memory.write_other (fun _ => []) h1 pack).trans (Memory.write_other (fun _ => []) h2 ans).symm
  subst m
  exact ⟨n,hn,hm⟩

end Grid.FiniteLower
