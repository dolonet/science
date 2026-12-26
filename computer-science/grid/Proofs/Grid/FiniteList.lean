import Grid.FinitePolynomial

/-! Traversals with access to the unchanged outer context. -/
namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]

namespace Realized
variable {f : α → β} {g : α → γ}

variable {l : α → List β}

theorem reverse (hl : Realized l) : Realized (fun x => (l x).reverse) := by
  let v (p : α × β × List β) := p.2.1 :: p.2.2
  have hv : Realized v := snd.left.cons snd.right
  have hc : Increments v 1 1 := by
    intro x a s
    simp only [v,cons_width,one_mul,pow_one]; omega
  apply (hl.fold (const []) hv hc).congr
  intro x
  suffices hh : ∀ (z t : List β), z.foldl (fun u i => i::u) t = z.reverse ++ t by
    simpa using hh (l x) []
  intro z
  induction z with
  | nil => simp
  | cons a t ih => intro s; rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc]; rfl

theorem foldr {v : α × β × γ → γ} {u : α → γ}
    (hl : Realized l) (hu : Realized u) (hv : Realized v) {K d : ℕ} (h : Increments v K d) :
    Realized (fun x => (l x).foldr (fun i s => v (x,i,s)) (u x)) := by
  apply (hl.reverse.fold hu hv h).congr
  intro x; rw [List.foldl_reverse]

theorem map {v : α × β → γ} (hl : Realized l) (hv : Realized v) :
    Realized (fun x => (l x).map (fun i => v (x,i))) := by
  let u (p : α × β × List γ) := v (p.1,p.2.1) :: p.2.2
  have hu : Realized u := (hv.comp (fst.pair snd.left)).cons snd.right
  obtain ⟨p,_,K,d,h⟩ := hv.polynomial
  have hc : Increments u (K+1) d := by
    intro x a s
    have hh := (h (x,a)).2
    rw [pair_width] at hh
    have he := Nat.one_le_pow d (width x+width a+1) (by omega)
    simp only [u,cons_width,Nat.succ_mul]; omega
  apply (hl.foldr (const []) hu hc).congr
  intro x; induction l x with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons,List.map_cons,ih]

theorem all {v : α × β → Bool} (hl : Realized l) (hv : Realized v) :
    Realized (fun x => (l x).all (fun i => v (x,i))) := by
  let u (p : α × β × Bool) := v (p.1,p.2.1) && p.2.2
  have hu : Realized u := (hv.comp (fst.pair snd.left)).and snd.right
  have hc : Increments u 1 0 := by intro x a _; simp [bit_width]
  apply (hl.foldr (const true) hu hc).congr
  intro x; induction l x with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons,List.all_cons,ih]

theorem any {v : α × β → Bool} (hl : Realized l) (hv : Realized v) :
    Realized (fun x => (l x).any (fun i => v (x,i))) := by
  let u (p : α × β × Bool) := v (p.1,p.2.1) || p.2.2
  have hu : Realized u := (hv.comp (fst.pair snd.left)).or snd.right
  have hc : Increments u 1 0 := by intro x a _; simp [bit_width]
  apply (hl.foldr (const false) hu hc).congr
  intro x; induction l x with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons,List.any_cons,ih]

end Realized
end Grid.FiniteProgram
