import Grid.Complexity

/-!
# Section 7. Rigidity and whole-figure dictionaries on a row

The relation Trans expresses equality of the black sets after two
nonnegative shifts, so that either direction of an integer shift is allowed.
-/

namespace Grid.Complexity
variable {n : ℕ}

def Trans (x y : Image n) : Prop :=
  ∃ a b : ℕ,
    (∀ i, x i = true → ∃ j, y j = true ∧ i.val + a = j.val + b) ∧
    (∀ j, y j = true → ∃ i, x i = true ∧ i.val + a = j.val + b)

theorem Trans.refl (x : Image n) : Trans x x :=
  ⟨0,0,(fun i h => ⟨i,h,rfl⟩),(fun i h => ⟨i,h,rfl⟩)⟩

theorem Trans.symm {x y : Image n} (h : Trans x y) : Trans y x := by
  obtain ⟨a,b,hxy,hyx⟩ := h
  refine ⟨b,a,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,he⟩ := hyx j hj
    exact ⟨i,hi,he.symm⟩
  · intro i hi
    obtain ⟨j,hj,he⟩ := hxy i hi
    exact ⟨j,hj,he.symm⟩

theorem Trans.trans {x y z : Image n} (h : Trans x y) (k : Trans y z) : Trans x z := by
  obtain ⟨a,b,hxy,hyx⟩ := h
  obtain ⟨c,d,hyz,hzy⟩ := k
  refine ⟨a+c,b+d,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,h1⟩ := hxy i hi
    obtain ⟨l,hl,h2⟩ := hyz j hj
    exact ⟨l,hl,by omega⟩
  · intro l hl
    obtain ⟨j,hj,h1⟩ := hzy l hl
    obtain ⟨i,hi,h2⟩ := hyx j hj
    exact ⟨i,hi,by omega⟩

def black (x : Image n) := ∃ i, x i = true

def blank (n : ℕ) : Image n := fun _ => false
def solid (n : ℕ) : Image n := fun _ => true
def spike (i : Fin n) : Image n := fun j => decide (i = j)

def Figure (f : FunctionOn n) : Prop :=
  ∃ g, black g ∧ ∀ x, f x ↔ Trans g x

def FigureDict (f : FunctionOn n) : Prop :=
  ∃ D : Finset (Image n), (∀ g ∈ D, black g) ∧ ∀ x, f x ↔ ∃ g ∈ D, Trans g x

theorem black_of_trans {x y : Image n} (h : Trans x y) (h1 : black x) : black y := by
  obtain ⟨a,b,hxy,_⟩ := h
  obtain ⟨i,hi⟩ := h1
  obtain ⟨j,hj,_⟩ := hxy i hi
  exact ⟨j,hj⟩

theorem not_black_iff (x : Image n) : ¬black x ↔ x = blank n := by
  constructor
  · intro h
    funext i
    cases hi : x i with
    | false => rfl
    | true => exact (h ⟨i,hi⟩).elim
  · rintro rfl ⟨i,hi⟩
    contradiction

theorem figureDict_iff (f : FunctionOn n) :
    FigureDict f ↔ ¬f (blank n) ∧ ∀ x y, Trans x y → f x → f y := by
  classical
  constructor
  · rintro ⟨D,hD,hf⟩
    constructor
    · intro he
      obtain ⟨g,hg,h⟩ := (hf _).mp he
      exact ((not_black_iff _).mpr rfl) (black_of_trans h (hD g hg))
    · intro x y h hx
      obtain ⟨g,hg,he⟩ := (hf _).mp hx
      exact (hf _).mpr ⟨g,hg,he.trans h⟩
  · rintro ⟨he,hc⟩
    refine ⟨Finset.univ.filter f,?_,?_⟩
    · intro g hg
      by_contra hb
      rw [not_black_iff] at hb
      exact he (hb ▸ (Finset.mem_filter.mp hg).2)
    · intro x
      constructor
      · intro hx
        exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩, Trans.refl x⟩
      · rintro ⟨g,hg,h⟩
        exact hc _ _ h (Finset.mem_filter.mp hg).2

theorem figureDict_black {f : FunctionOn n} (h : ∀ x, f x ↔ black x) : FigureDict f := by
  rw [figureDict_iff]
  exact ⟨fun hx => ((not_black_iff _).mpr rfl) ((h _).mp hx),
    fun _ _ ht hx => (h _).mpr (black_of_trans ht ((h _).mp hx))⟩

def allStarts (n : ℕ) (hn : 0 < n) (mode : Mode) : Rule n mode where
  pattern i := if i = 0 then some true else none
  first := by simp
  starts s := s < n
  hasStart := ⟨0,hn⟩
  valid := by
    intro s hs j hj
    by_cases h : j = 0
    · simpa [h] using hs
    · simp [h] at hj
  complete := by
    intro _ s hs
    simpa using hs 0 (by simp)
  dense := by
    intro _ i j hij hj
    by_cases h : j = 0
    · have h' : i = 0 := by omega
      simp [h']
    · simp [h] at hj

theorem allStarts_iff (hn : 0 < n) (mode : Mode) (x : Image n) :
    (allStarts n hn mode).accepts x ↔ black x := by
  constructor
  · rintro ⟨s,hs,h⟩
    have hsn : s < n := hs
    exact ⟨⟨s,hsn⟩,h _ true (by simp [Rule.term,allStarts])⟩
  · rintro ⟨i,hi⟩
    refine ⟨i.val,i.isLt,?_⟩
    intro j c hj
    by_cases h : i = j
    · subst j
      simpa [hi] using (show true = c from by simpa [Rule.term,allStarts] using hj)
    · have hv : i.val ≠ j.val := fun he => h (Fin.ext he)
      by_cases hl : i.val ≤ j.val
      · have hh : j.val - i.val ≠ 0 := by omega
        simp [Rule.term,allStarts, hl, hh] at hj
      · simp [Rule.term, hl] at hj

theorem search_black (hn : 0 < n) (mode : Mode) {f : FunctionOn n}
    (h : ∀ x, f x ↔ black x) : Search mode f :=
  ⟨allStarts n hn mode, fun x => (h x).trans (allStarts_iff hn mode x).symm⟩

theorem search_rigid (mode : Mode) {f : FunctionOn n} (h : Search mode f)
    (h0 : ¬ f (blank n)) (h1 : ∀ i, f (spike i)) (hall : f (solid n)) :
    ∀ x, f x ↔ black x := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨s,hs,hss⟩ := (hp _).mp hall
  intro x
  constructor
  · intro hx
    by_contra hb
    exact h0 (((not_black_iff _).mp hb) ▸ hx)
  · rintro ⟨i,hi⟩
    obtain ⟨t,ht,htx⟩ := (hp _).mp (h1 i)
    refine (hp _).mpr ⟨t,ht,?_⟩
    intro j c hj
    have hpos : c = true :=
      p.rebase hs t (fun l b hl => (hss l b hl).symm) j c hj
    have he : i = j := by simpa [spike,hpos] using htx j c hj
    rwa [← he,hpos]

end Grid.Complexity

