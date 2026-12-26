import Grid.LogGraphWords

/-! A forward loop on two counters, with a list denotation for proofs.
The loop does not materialize the enumeration. -/
namespace Grid.LogGraph.Tape

def scanFrom {σ : Type} {n : ℕ} (f : σ → Fin n → σ) :
    (j k : ℕ) → j+k ≤ n → σ → σ
  | _, 0, _, s => s
  | j, k+1, h, s =>
    scanFrom f (j+1) k (by omega) (f s ⟨j,by omega⟩)

def indices (n : ℕ) : (j k : ℕ) → j+k ≤ n → List (Fin n)
  | _, 0, _ => []
  | j, k+1, h => ⟨j,by omega⟩ :: indices n (j+1) k (by omega)

theorem scanFrom_eq {σ : Type} {n : ℕ} (f : σ → Fin n → σ)
    (j k : ℕ) (h : j+k ≤ n) (s : σ) :
    scanFrom f j k h s = (indices n j k h).foldl f s := by
  induction k generalizing j s with
  | zero => rfl
  | succ k ih => exact ih (j+1) (by omega) (f s ⟨j,by omega⟩)

theorem indices_length (n j k : ℕ) (h : j+k ≤ n) : (indices n j k h).length = k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp only [indices,List.length_cons,ih]

private theorem index_val (n j k : ℕ) (h : j+k ≤ n) (i : ℕ)
    (hi : i < (indices n j k h).length) : ((indices n j k h).get ⟨i,hi⟩).val = j+i := by
  induction k generalizing j i with
  | zero => simp [indices] at hi
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change ((indices n (j+1) k (by omega)).get ⟨i,by
        rw [indices_length]
        rw [indices_length] at hi
        omega⟩).val = j+(i+1)
      rw [ih]
      omega

theorem full_indices (n : ℕ) : indices n 0 n (by omega) = List.finRange n := by
  apply List.ext_get (by rw [indices_length,List.length_finRange])
  intro i hi hj
  rw [List.get_finRange]
  apply Fin.ext
  simpa only [zero_add] using index_val n 0 n _ i hi

def foreach {σ : Type} {n : ℕ} (f : σ → Fin n → σ) (s : σ) : σ :=
  scanFrom f 0 n (by omega) s

theorem foreach_eq {σ : Type} {n : ℕ} (f : σ → Fin n → σ) (s : σ) :
    foreach f s = (List.finRange n).foldl f s := by
  rw [foreach,scanFrom_eq,full_indices]

theorem fold_bind {α β σ : Type} (L : List α) (g : α → List β)
    (f : σ → β → σ) (s : σ) :
    (L.bind g).foldl f s = L.foldl (fun r a => (g a).foldl f r) s := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih => simp only [List.cons_bind,List.foldl_append,List.foldl_cons,ih]

theorem fold_filterMap {α β σ : Type} (L : List α) (g : α → Option β)
    (f : σ → β → σ) (s : σ) :
    (L.filterMap g).foldl f s =
      L.foldl (fun r a => match g a with | none => r | some b => f r b) s := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih =>
    cases h : g a <;> simp only [List.filterMap_cons,List.foldl_cons,h,ih]

end Grid.LogGraph.Tape
