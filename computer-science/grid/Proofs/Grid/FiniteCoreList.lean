import Grid.FiniteCoreBasic

namespace Grid.FiniteProgram
variable {α β γ δ : Type} [Data α] [Data β] [Data γ] [Data δ]
namespace Core
variable {l : α → List β}

theorem reverse (hl : Core l) : Core (fun x => (l x).reverse) := by
  let v (p : α × β × List β) := p.2.1 :: p.2.2
  have hv : Core v := snd.left.cons snd.right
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
    (hl : Core l) (hu : Core u) (hv : Core v) {K d : ℕ} (h : Increments v K d) :
    Core (fun x => (l x).foldr (fun i s => v (x,i,s)) (u x)) := by
  apply (hl.reverse.fold hu hv h).congr
  intro x; rw [List.foldl_reverse]


theorem inc_size (n : ℕ) : width (n+1) ≤ width n + 2 := by
  have hh := arithmetic_size .plus n 1
  simp only [num_width,Op.act,show Nat.size 1 = 1 from rfl] at hh ⊢
  omega

theorem len (hl : Core l) : Core (fun x => (l x).length) := by
  let v (p : α × β × ℕ) := p.2.2+1
  have hv : Core v := snd.right.add (const 1)
  have hc : Increments v 2 0 := by
    intro x a s; simp only [v,pow_zero,mul_one]; exact inc_size s
  apply (hl.foldr (const 0) hv hc).congr
  intro x; induction l x with
  | nil => rfl
  | cons a t ih => rw [List.foldr_cons,List.length_cons,← ih]

def visit (p : (List β × ℕ) × β × ℕ × Option β) :=
  (p.2.2.1 + 1,if p.2.2.1 = p.1.2 then some p.2.1 else p.2.2.2)

theorem visit_code : Core (@visit β) := by
  apply ((snd.right.left.add (const 1)).pair ((snd.right.left.eqNum fst.right).branch
    snd.left.wrap snd.right.right)).congr
  intro p; simp only [visit,decide_eq_true_eq]

theorem visit_inc : Increments (@visit β) 3 1 := by
  rintro x a ⟨i,s⟩
  have h := inc_size i
  simp only [visit,pair_width,pow_one]
  split <;> try rw [some_width]
  all_goals omega

theorem visited (x : List β × ℕ) (xs : List β) :
    xs.foldl (fun s a => visit (x,a,s)) (0,none) = (xs.length,xs.get? x.2) := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton ys a ih =>
    rw [List.foldl_append,ih,List.foldl_cons,List.foldl_nil,visit,List.length_append,
      List.length_singleton]
    dsimp only
    by_cases h : x.2 < ys.length
    · rw [if_neg (by omega),List.get?_append h]
    · rw [List.get?_append_right (by omega),List.get?_eq_none.mpr (by omega : ys.length ≤ x.2)]
      by_cases he : ys.length = x.2
      · rw [if_pos he,← he,Nat.sub_self]; rfl
      · rw [if_neg he,List.get?_eq_none.mpr (by simp; omega)]

theorem index : Core (fun x : List β × ℕ => x.1.get? x.2) := by
  apply (fst.fold (const (0,none)) visit_code visit_inc).right.congr
  intro x; rw [visited]

end Core
end Grid.FiniteProgram
