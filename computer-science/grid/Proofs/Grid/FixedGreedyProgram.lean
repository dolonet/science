import Grid.FiniteCollection

/-! Greedy covering on two explicit lists. A candidate carries both
its record bits and the indices of its accepted truth rows. -/
namespace Grid.FixedGreedy
open FiniteProgram FiniteProgram.Realized
variable {α : Type} [Data α]

abbrev Tag := List Bool × List ℕ
abbrev State := List ℕ × List Tag

def covered (t : Tag) (r : ℕ) := t.2.any (fun j => decide (j = r))
def gain (U : List ℕ) (t : Tag) := (U.filter (covered t)).length

def prefer (U : List ℕ) (a b : Tag) := if decide (gain U b ≤ gain U a) then a else b

def pick (U : List ℕ) (C : List Tag) := C.foldr (prefer U) ([],[])

theorem pick_mem (U : List ℕ) (C : List Tag) : pick U C ∈ C ∨ pick U C = ([],[]) := by
  induction C with
  | nil => exact .inr rfl
  | cons a t ih =>
    change prefer U a (pick U t) ∈ a::t ∨ prefer U a (pick U t) = ([],[])
    unfold prefer
    split
    · exact .inl (List.mem_cons_self ..)
    · exact ih.imp (List.mem_cons_of_mem _) id

def update (C : List Tag) (s : State) : State :=
  if decide (s.1.length = 0) then s else
    let a := pick s.1 C
    (s.1.filter (fun r => !(covered a r)),a::s.2)

def select (C : List Tag) (U : List ℕ) :=
  (U.foldl (fun s _ => update C s) (U,[])).2.reverse

variable {U : α → List ℕ} {a b : α → Tag} {C : α → List Tag}

theorem covered_code {r : α → ℕ} (ha : Realized a) (hr : Realized r) :
    Realized (fun x => covered (a x) (r x)) :=
  ha.right.any (snd.eqNum (hr.comp fst))

theorem gain_code (hU : Realized U) (ha : Realized a) :
    Realized (fun x => gain (U x) (a x)) :=
  (hU.filter (covered_code (ha.comp fst) snd)).len

theorem pick_code (hU : Realized U) (hC : Realized C) :
    Realized (fun x => pick (U x) (C x)) := by
  let f (z : α × Tag × Tag) := prefer (U z.1) z.2.1 z.2.2
  have hf : Realized f := ((gain_code (hU.comp fst) snd.right).le
    (gain_code (hU.comp fst) snd.left)).branch snd.left snd.right
  have hg : Increments f 1 1 := by
    intro x a b; simp only [f,prefer,one_mul,pow_one]; split <;> omega
  exact hC.foldr (const ([],[])) hf hg

theorem update_code {s : α → State} (hC : Realized C) (hs : Realized s) :
    Realized (fun x => update (C x) (s x)) := by
  have hp := pick_code hs.left hC
  exact (hs.left.len.eqNum (const 0)).branch hs
    ((hs.left.filter (covered_code (hp.comp fst) snd).not).pair (hp.cons hs.right))

theorem update_size (l : List Tag) (s : State) :
    width (update l s) ≤ width s+width l+1 := by
  rcases s with ⟨u,z⟩
  have hm : width (pick u l) ≤ width l := by
    rcases pick_mem u l with h|h
    · exact (Nat.le_succ _).trans (member_width h)
    · rw [h,pair_width,nil_width,nil_width]; exact Nat.zero_le _
  rw [pair_width u z]
  simp only [update]
  split
  · rw [pair_width]; omega
  · rw [pair_width,cons_width]
    have := filter_width u (fun r => !(covered (pick u l) r))
    omega

theorem select_code (hC : Realized C) (hU : Realized U) :
    Realized (fun x => select (C x) (U x)) := by
  let f (z : (List Tag × List ℕ) × ℕ × State) := update z.1.1 z.2.2
  have hf : Realized f := update_code fst.left snd.right
  have hg : Increments f 1 1 := by
    rintro ⟨c,u⟩ i s
    apply (update_size c s).trans
    rw [pair_width c u,one_mul,pow_one]; omega
  exact (snd.fold (snd.pair (const [])) hf hg).right.reverse.comp (hC.pair hU)

end Grid.FixedGreedy
