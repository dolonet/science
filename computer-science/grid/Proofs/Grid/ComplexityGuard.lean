import Grid.Complexity

/-!
# Section 7.3. Proposition 17

Reduction from Min-DNF on explicit truth tables. Both directions preserve the
threshold, including k = 0 and zero interior variables. No restriction is
imposed on overlaps of terms.
-/
namespace Grid.Complexity
variable {m : ℕ} {mode : Mode}

def surround {α : Type} (b : α) (x : Fin m → α) : Fin (m+2) → α :=
  Fin.cases b (Fin.lastCases b x)

def inside {α : Type} (x : Fin (m+2) → α) : Fin m → α :=
  fun i => x i.castSucc.succ

@[simp] theorem surround_left {α : Type} (b : α) (x : Fin m → α) :
    surround b x 0 = b := by simp [surround]

@[simp] theorem surround_right {α : Type} (b : α) (x : Fin m → α) :
    surround b x (Fin.last (m+1)) = b := by
  change surround b x (Fin.last m).succ = b
  unfold surround
  rw [Fin.cases_succ, Fin.lastCases_last]

@[simp] theorem inside_surround {α : Type} (b : α) (x : Fin m → α) :
    inside (surround b x) = x := by
  funext i
  simp [inside, surround]

theorem allCells {P : Fin (m+2) → Prop} (l : P 0) (r : P (Fin.last (m+1)))
    (mid : ∀ i : Fin m, P i.castSucc.succ) : ∀ i, P i :=
  Fin.cases l (Fin.lastCases r mid)

def bothEnds (x : Image (m+2)) :=
  x 0 = true ∧ x (Fin.last (m+1)) = true

def guarded (f : FunctionOn m) (x : Image (m+2)) : Prop :=
  bothEnds x ∧ f (inside x)

theorem table_card (m : ℕ) : Fintype.card (Image m) = 2^m := by
  simp [Image, Fintype.card_fun]

theorem fourfold (m : ℕ) : Fintype.card (Image (m+2)) = 4 * Fintype.card (Image m) := by
  rw [table_card,table_card,pow_add, Nat.mul_comm]
  rfl

theorem holds_surround (t : Term m) (x : Image (m+2)) :
    Holds (surround (some true) t) x ↔ bothEnds x ∧ Holds t (inside x) := by
  constructor
  · intro h
    exact ⟨⟨h 0 true (by simp), h _ true (by simp)⟩,
      fun i b hi => h i.castSucc.succ b (by simpa [surround] using hi)⟩
  · rintro ⟨⟨l,r⟩,h⟩
    refine allCells ?_ ?_ ?_
    · simp [l]
    · simp [r]
    · intro i
      simpa [inside,surround] using h i

theorem dnf_to_dictionary (f : FunctionOn m) (k : ℕ) (hmode : mode ≠ .I)
    (h : DNF f k) : Dictionary mode (guarded f) k := by
  obtain ⟨r,hr,t,ht⟩ := h
  refine ⟨r,hr,fun j => screen mode (surround (some true) (t j))
    (by simp) (by simp) (fun hm => (hmode hm).elim), ?_⟩
  intro x
  simp only [guarded,ht,screen_accepts,holds_surround]
  constructor
  · rintro ⟨hx,j,hj⟩
    exact ⟨j,hx,hj⟩
  · rintro ⟨j,hx,hj⟩
    exact ⟨hx,j,hj⟩

theorem Rule.endpoints (p : Rule (m+2) mode)
    (h : ∀ x, p.accepts x → bothEnds x) {s} (hs : p.starts s) :
    p.term s 0 = some true ∧ p.term s (Fin.last (m+1)) = some true := by
  have ⟨l,r⟩ := h _ ⟨s,hs,holds_fill (p.term s) false⟩
  constructor
  · unfold fill at l
    cases he : p.term s 0 with
    | none => simp [he] at l
    | some b => simpa [he] using congrArg some l
  · unfold fill at r
    cases he : p.term s (Fin.last (m+1)) with
    | none => simp [he] at r
    | some b => simpa [he] using congrArg some r

theorem Rule.guard_start (p : Rule (m+2) mode)
    (h : ∀ x, p.accepts x → bothEnds x) {s} (hs : p.starts s) : s = 0 := by
  have hl := (p.endpoints h hs).1
  by_contra hne
  simp [Rule.term,hne] at hl

/-- Even in mode R, the mask has only one feasible placement. -/
theorem Rule.guard_unique (p : Rule (m+2) mode)
    (h : ∀ x, p.accepts x → bothEnds x) (s : ℕ) :
    p.starts s ↔ s = 0 ∧ Fits (m+2) p.pattern s := by
  constructor
  · intro hs
    exact ⟨p.guard_start h hs,p.valid s hs⟩
  · obtain ⟨v,hv⟩ := p.hasStart
    have e := p.guard_start h hv
    rintro ⟨rfl,_⟩
    rwa [e] at hv

theorem Rule.guard_fits (p : Rule (m+2) mode)
    (h : ∀ x, p.accepts x → bothEnds x) (s : ℕ) :
    Fits (m+2) p.pattern s ↔ s = 0 := by
  obtain ⟨v,hv⟩ := p.hasStart
  have e := p.guard_start h hv
  subst v
  have hpat : p.pattern (m+1) = some true := by
    simpa [Rule.term,Fin.last] using (p.endpoints h hv).2
  constructor
  · intro hs
    have hh := hs (m+1) (by simp [hpat])
    omega
  · rintro rfl
    exact p.valid 0 hv

theorem Rule.guard_term (p : Rule (m+2) mode)
    (h : ∀ x, p.accepts x → bothEnds x) :
    p.term 0 = surround (some true) (inside (p.term 0)) := by
  obtain ⟨v,hv⟩ := p.hasStart
  have e := p.guard_start h hv
  subst v
  funext i
  exact allCells (P := fun i =>
    p.term 0 i = surround (some true) (inside (p.term 0)) i)
    (by simpa using (p.endpoints h hv).1)
    (by simpa using (p.endpoints h hv).2)
    (fun j => by simp [surround, inside]) i

theorem Rule.reduce (p : Rule (m+2) mode)
    (h : ∀ x, p.accepts x → bothEnds x) (x : Image m) :
    p.accepts (surround true x) ↔ Holds (inside (p.term 0)) x := by
  have h0 := (p.guard_unique h 0).mpr ⟨rfl,(p.guard_fits h 0).mpr rfl⟩
  have he : Holds (p.term 0) (surround true x) ↔ Holds (inside (p.term 0)) x := by
    conv => lhs; rw [p.guard_term h]
    simp [holds_surround,bothEnds]
  constructor
  · rintro ⟨s,hs,hx⟩
    rw [p.guard_start h hs] at hx
    exact he.mp hx
  · intro hx
    exact ⟨0,h0,he.mpr hx⟩

theorem dictionary_to_dnf (f : FunctionOn m) (k : ℕ)
    (h : Dictionary mode (guarded f) k) : DNF f k := by
  obtain ⟨r,hr,p,hp⟩ := h
  have hb (j : Fin r) : ∀ x, (p j).accepts x → bothEnds x :=
    fun x hx => ((hp x).mpr ⟨j,hx⟩).1
  refine ⟨r,hr,fun j => inside ((p j).term 0), ?_⟩
  intro x
  have hh : f x ↔ ∃ j, (p j).accepts (surround true x) := by
    simpa [guarded,bothEnds] using hp (surround true x)
  exact hh.trans (exists_congr fun j => (p j).reduce (hb j) x)

theorem proposition17_reduction (f : FunctionOn m) (k : ℕ) (hm : mode ≠ .I) :
    Dictionary mode (guarded f) k ↔ DNF f k :=
  ⟨dictionary_to_dnf f k,dnf_to_dictionary f k hm⟩

end Grid.Complexity

