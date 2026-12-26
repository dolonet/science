import Grid.GuardRunFields

/-! Stream signed records using the same port examined by the reader.
No list of decoded references is kept. The policy's cost is explicit
and is admitted only after the two literal counts are bounded. -/
namespace Grid.GuardRun
open Grid.Complexity.CookTableau (Scan)
open Grid.RectReader Grid.ScanDigits Grid.BookTape

structure PolicyMeter (allow : ℕ → ℕ → Bool) where
  run : ℕ → ℕ → Scan Bool
  cap : ℕ → ℕ
  agrees : ∀ a b, (run a b).value = allow a b
  bounded : ∀ M a b, a ≤ M → b ≤ M → (run a b).visits ≤ cap M

def refsAux (w m : ℕ) : ℕ → List Bool → ℕ → Scan (Option (List Bool))
  | 0,s,n => ⟨some s,n+1⟩
  | k+1,s,n =>
    let r := fixedScan w s
    match r.value with
    | none => ⟨none,n+r.visits+1⟩
    | some (a,t) =>
      if a < m then refsAux w m k t (n+r.visits+2) else ⟨none,n+r.visits+2⟩

def refsScan (w m k : ℕ) (s : List Bool) := refsAux w m k s 0

theorem refsAux_value (w m k : ℕ) (s : List Bool) (n : ℕ) :
    (refsAux w m k s n).value = refsRead w m k s := by
  induction k generalizing s n with
  | zero => rfl
  | succ k ih =>
    simp only [refsAux,refsRead,fixedScan_value,Bind.bind,Option.bind]
    rcases (fixedField w s) with _|⟨a,t⟩
    · rfl
    · dsimp only
      by_cases h : a < m
      · simp only [if_pos h,ih]
      · simp only [if_neg h]

@[simp] theorem refsScan_value (w m k : ℕ) (s : List Bool) :
    (refsScan w m k s).value = refsRead w m k s := refsAux_value ..

theorem refsAux_bounds (w m k : ℕ) (s : List Bool) (n M : ℕ) (hs : s.length ≤ M) :
    (refsAux w m k s n).visits ≤ n+k*(2*M+3)+1 ∧
      ∀ t, (refsAux w m k s n).value = some t → t.length ≤ M := by
  induction k generalizing s n with
  | zero =>
    refine ⟨by simp [refsAux],?_⟩
    intro t h
    exact (congrArg List.length (Option.some.inj h)).symm.trans_le hs
  | succ k ih =>
    have hn := Nat.zero_le (k*(2*M+3))
    have hv := (fixedScan_visits w s).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hs) 1)
    simp only [refsAux]
    cases h : (fixedScan w s).value with
    | none =>
      dsimp only
      refine ⟨?_,fun _ h => by contradiction⟩
      rw [Nat.succ_mul k (2*M+3)]
      omega
    | some x =>
      rcases x with ⟨a,t⟩
      dsimp only
      by_cases ha : a < m
      · simp only [if_pos ha]
        obtain ⟨hh,hkeep⟩ := ih t (n+(fixedScan w s).visits+2) ((fixed_tail h).trans hs)
        refine ⟨hh.trans ?_,hkeep⟩
        rw [Nat.succ_mul k (2*M+3)]
        omega
      · simp only [if_neg ha]
        refine ⟨?_,fun _ h => by contradiction⟩
        rw [Nat.succ_mul k (2*M+3)]
        omega

theorem refsScan_visits (w m k : ℕ) (s : List Bool) {M : ℕ} (h : s.length ≤ M) :
    (refsScan w m k s).visits ≤ k*(2*M+3)+1 := by
  simpa only [refsScan,zero_add] using (refsAux_bounds w m k s 0 M h).1

def sideScan (B m : ℕ) (tag : Bool) (bits : List Bool) : Scan (Option (ℕ × List Bool)) :=
  next (tagScan tag bits) fun s =>
  next (fixedScan (refsWidth B) s) fun (k,t) =>
    if k ≤ B then next (refsScan (refsWidth B) m k t) (fun u => ⟨some (k,u),1⟩)
    else ⟨none,1⟩

@[simp] theorem sideScan_value (B m : ℕ) (tag : Bool) (s : List Bool) :
    (sideScan B m tag s).value = sideRead B m tag s := by
  simp only [sideScan,sideRead,next_value,tagScan_value,Bind.bind]
  congr 1
  funext t
  congr 1
  funext ⟨k,u⟩
  split <;> simp only [next_value,refsScan_value]

def sideCap (M B : ℕ) := B*(2*M+3)+2*M+7

theorem sideScan_visits (B m : ℕ) (tag : Bool) (s : List Bool) {M : ℕ} (hs : s.length ≤ M) :
    (sideScan B m tag s).visits ≤ sideCap M B := by
  unfold sideScan
  refine (next_visits (tagScan tag s) _ 1 ((2*M+1)+(B*(2*M+3)+3)+1) le_rfl ?_).trans_eq
    (by unfold sideCap; ring)
  intro t ht
  have ht' := (tag_tail ht).trans hs
  apply next_visits _ _ (2*M+1) (B*(2*M+3)+3)
  · exact (fixedScan_visits _ t).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ht') 1)
  intro r hr
  rcases r with ⟨k,u⟩
  have hu : u.length ≤ M := (fixed_tail hr).trans ht'
  dsimp only
  by_cases hk : k ≤ B
  · rw [if_pos hk]
    have hr := (refsScan_visits (refsWidth B) m k u hu).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) 1)
    exact (next_visits _ (fun u => ⟨some (k,u),1⟩) (B*(2*M+3)+1) 1 hr
      (fun _ _ => le_rfl)).trans_eq (by ring)
  · rw [if_neg hk]
    exact (by decide : 1 ≤ 3).trans (Nat.le_add_left _ _)

theorem side_limits {B m : ℕ} (hm : m ≤ B) {tag : Bool} {s : List Bool} {r : ℕ × List Bool}
    (hr : (sideScan B m tag s).value = some r) : r.1 ≤ B ∧ r.2.length ≤ s.length := by
  rw [sideScan_value] at hr
  obtain ⟨a,_,hB,hs⟩ := (sideRead_exact hm tag s r.1 r.2).mp hr
  exact ⟨hB,by rw [hs,List.length_append]; exact Nat.le_add_left _ _⟩

def rowScan {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (B m : ℕ) (s : List Bool) : Scan (Option (List Bool)) :=
  next (tagScan true s) fun t =>
  next (sideScan B m false t) fun (a,u) =>
  next (sideScan B m true u) fun (b,v) =>
    let z := c.run a b
    ⟨if z.value then some v else none,z.visits+1⟩

@[simp] theorem rowScan_value {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (B m : ℕ) (s : List Bool) :
    (rowScan c B m s).value = RectReader.rowRead B m allow s := by
  simp only [rowScan,RectReader.rowRead,next_value,tagScan_value,sideScan_value,Bind.bind,c.agrees]

def rowCap (cap : ℕ → ℕ) (M B : ℕ) := 2*sideCap M B+cap M+5

theorem rowScan_visits {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (B m : ℕ)
    (hm : m ≤ B) (s : List Bool) {M : ℕ} (hs : s.length ≤ M) (hB : B ≤ M) :
    (rowScan c B m s).visits ≤ rowCap c.cap M B := by
  unfold rowScan
  refine (next_visits (tagScan true s) _ 1 (sideCap M B+(sideCap M B+(c.cap M+1)+1)+1) le_rfl ?_).trans_eq
    (by unfold rowCap; ring)
  intro t ht
  have ht' := (tag_tail ht).trans hs
  apply next_visits _ _ (sideCap M B) (sideCap M B+(c.cap M+1)+1) (sideScan_visits B m false t ht')
  intro r hr
  rcases r with ⟨a,u⟩
  obtain ⟨ha,hu⟩ := side_limits hm hr
  apply next_visits _ _ (sideCap M B) (c.cap M+1) (sideScan_visits B m true u (hu.trans ht'))
  intro r hr
  rcases r with ⟨b,v⟩
  exact Nat.add_le_add_right (c.bounded M a b (ha.trans hB) ((side_limits hm hr).1.trans hB)) 1

theorem row_tail {allow : ℕ → ℕ → Bool} {c : PolicyMeter allow} {B m : ℕ} (hm : m ≤ B)
    {s t : List Bool} (h : (rowScan c B m s).value = some t) : t.length ≤ s.length := by
  rw [rowScan_value] at h
  obtain ⟨_,_,rfl⟩ := (rowRead_exact hm allow s t).mp h
  rw [List.length_append]
  exact Nat.le_add_left _ _

def rowsAux {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (B m : ℕ) :
    ℕ → List Bool → ℕ → Scan (Option (List Bool))
  | 0,s,cost => ⟨some s,cost+1⟩
  | k+1,s,cost =>
    let r := rowScan c B m s
    match r.value with
    | none => ⟨none,cost+r.visits+1⟩
    | some t => rowsAux c B m k t (cost+r.visits+1)

def rowsScan {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (B m k : ℕ) (s : List Bool) :=
  rowsAux c B m k s 0

theorem rowsAux_value {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (B m k : ℕ) (s : List Bool) (n : ℕ) :
    (rowsAux c B m k s n).value = rowsRead B m allow k s := by
  induction k generalizing s n with
  | zero => rfl
  | succ k ih =>
    simp only [rowsAux,rowsRead,rowScan_value]
    cases RectReader.rowRead B m allow s with
    | none => rfl
    | some t => exact ih _ _

@[simp] theorem rowsScan_value {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (B m k : ℕ) (s : List Bool) :
    (rowsScan c B m k s).value = rowsRead B m allow k s := rowsAux_value ..

theorem rowsAux_visits {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (B m k : ℕ) (hm : m ≤ B)
    (s : List Bool) (n M : ℕ) (hs : s.length ≤ M) (hB : B ≤ M) :
    (rowsAux c B m k s n).visits ≤ n+k*(rowCap c.cap M B+1)+1 := by
  induction k generalizing s n with
  | zero => simp [rowsAux]
  | succ k ih =>
    have hrow := rowScan_visits c B m hm s hs hB
    simp only [rowsAux]
    cases h : (rowScan c B m s).value with
    | none =>
      dsimp only
      rw [Nat.succ_mul k (rowCap c.cap M B+1)]
      have hn := Nat.zero_le (k*(rowCap c.cap M B+1))
      omega
    | some t =>
      apply (ih t _ ((row_tail hm h).trans hs)).trans
      rw [Nat.succ_mul k (rowCap c.cap M B+1)]
      omega

theorem rowsScan_visits {allow : ℕ → ℕ → Bool} (c : PolicyMeter allow) (B m k : ℕ) (hm : m ≤ B)
    (s : List Bool) {M : ℕ} (hs : s.length ≤ M) (hB : B ≤ M) :
    (rowsScan c B m k s).visits ≤ k*(rowCap c.cap M B+1)+1 := by
  simpa only [rowsScan,zero_add] using rowsAux_visits c B m k hm s 0 M hs hB

end Grid.GuardRun
