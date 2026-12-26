import Grid.MatchCostInput

/-! Charges for actual finite list scans. Charge one visit per list node
and one additional visit for termination. A callback has its own cost. -/
namespace Grid.MatchCost

def anyScan {α : Type} (f : α → Bool × ℕ) : List α → Bool × ℕ
  | [] => (false,1)
  | a :: xs =>
    let r := f a
    if r.1 then (true,r.2+1)
    else let t := anyScan f xs; (t.1,r.2+t.2+1)

theorem anyScan_value {α : Type} (f : α → Bool × ℕ) (xs : List α) :
    (anyScan f xs).1 = xs.any (fun a => (f a).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : (f a).1 <;> simp [anyScan,h,ih]

theorem anyScan_bound {α : Type} (f : α → Bool × ℕ) (xs : List α) {K : ℕ}
    (h : ∀ a ∈ xs, (f a).2 ≤ K) :
    (anyScan f xs).2 ≤ (K+1)*xs.length+1 := by
  induction xs with
  | nil => simp [anyScan]
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases he : (f a).1 <;> simp only [anyScan,he,Bool.false_eq_true,if_false,if_true,
      List.length_cons,Nat.mul_succ] <;> omega

def allScan {α : Type} (f : α → Bool × ℕ) (xs : List α) : Bool × ℕ :=
  let r := anyScan (fun a => (!(f a).1,(f a).2)) xs
  (!r.1,r.2)

theorem allScan_value {α : Type} (f : α → Bool × ℕ) (xs : List α) :
    (allScan f xs).1 = xs.all (fun a => (f a).1) := by
  simp only [allScan,anyScan_value]
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases ha : (f a).1 <;> simp [ha,List.any,List.all,ih]

theorem allScan_bound {α : Type} (f : α → Bool × ℕ) (xs : List α) {K : ℕ}
    (h : ∀ a ∈ xs, (f a).2 ≤ K) :
    (allScan f xs).2 ≤ (K+1)*xs.length+1 := anyScan_bound _ _ h

def countScan {α : Type} (f : α → Bool × ℕ) : List α → ℕ × ℕ
  | [] => (0,1)
  | a :: xs =>
    let r := f a
    let t := countScan f xs
    (r.1.toNat+t.1,r.2+t.2+1)

theorem countScan_value {α : Type} (f : α → Bool × ℕ) (xs : List α) :
    (countScan f xs).1 = xs.countP (fun a => (f a).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.countP_eq_length_filter] at ih ⊢
    cases h : (f a).1 <;> simp [countScan,h,ih,Nat.add_comm]

theorem countScan_bound {α : Type} (f : α → Bool × ℕ) (xs : List α) {K : ℕ}
    (h : ∀ a ∈ xs, (f a).2 ≤ K) :
    (countScan f xs).2 ≤ (K+1)*xs.length+1 := by
  induction xs with
  | nil => simp [countScan]
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [countScan,List.length_cons,Nat.mul_succ]
    omega

def mapScan {α β : Type} (f : α → β × ℕ) : List α → List β × ℕ
  | [] => ([],1)
  | a :: xs =>
    let r := f a
    let t := mapScan f xs
    (r.1::t.1,r.2+t.2+1)

theorem mapScan_value {α β : Type} (f : α → β × ℕ) (xs : List α) :
    (mapScan f xs).1 = xs.map (fun a => (f a).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [mapScan,List.map_cons,ih]

theorem mapScan_bound {α β : Type} (f : α → β × ℕ) (xs : List α) {K : ℕ}
    (h : ∀ a ∈ xs, (f a).2 ≤ K) :
    (mapScan f xs).2 ≤ (K+1)*xs.length+1 := by
  induction xs with
  | nil => simp [mapScan]
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [mapScan,List.length_cons,Nat.mul_succ]
    omega

def filterScan {α : Type} (f : α → Bool × ℕ) : List α → List α × ℕ
  | [] => ([],1)
  | a :: xs =>
    let r := f a
    let t := filterScan f xs
    (if r.1 then a::t.1 else t.1,r.2+t.2+1)

theorem filterScan_value {α : Type} (f : α → Bool × ℕ) (xs : List α) :
    (filterScan f xs).1 = xs.filter (fun a => (f a).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [filterScan,List.filter_cons,ih]

theorem filterScan_bound {α : Type} (f : α → Bool × ℕ) (xs : List α) {K : ℕ}
    (h : ∀ a ∈ xs, (f a).2 ≤ K) :
    (filterScan f xs).2 ≤ (K+1)*xs.length+1 := by
  induction xs with
  | nil => simp [filterScan]
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [filterScan,List.length_cons,Nat.mul_succ]
    omega

end Grid.MatchCost
