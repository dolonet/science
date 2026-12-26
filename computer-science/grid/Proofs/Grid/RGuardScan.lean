import Grid.RegisterSyntax
import Grid.RectReaderDecision

/-! Scan a unary field with one bounded counter and a read-only input.
The counter advances only while every bit in the prefix is set. -/
namespace Grid.Register.RGuard

open RectReader

def prefixStep (p : ℕ → Bool) (j a : ℕ) : ℕ :=
  if j = a ∧ p j then a+1 else a

def prefixOnes (p : ℕ → Bool) (n : ℕ) : ℕ := iterate (prefixStep p) 0 n

theorem prefix_spec (p : ℕ → Bool) (n : ℕ) :
    let a := prefixOnes p n
    a ≤ n ∧ (∀ j < a, p j = true) ∧ (a < n → p a = false) := by
  induction n with
  | zero => simp [prefixOnes,iterate]
  | succ n ih =>
    dsimp only at ih ⊢
    rw [show prefixOnes p (n+1) = prefixStep p n (prefixOnes p n) from rfl]
    generalize prefixOnes p n = a at ih ⊢
    obtain ⟨hle,ht,hf⟩ := ih
    by_cases he : n = a
    · rw [← he] at hle ht hf ⊢
      cases hp : p n with
      | true =>
        simp only [prefixStep,hp,and_self,if_true]
        exact ⟨le_rfl,fun j hj => if h : j = n then h ▸ hp else ht j (by omega),
          fun h => False.elim (Nat.lt_irrefl _ h)⟩
      | false => simpa [prefixStep,hp] using ht
    · have hlt : a < n := by omega
      simp only [prefixStep,he,false_and,if_false]
      exact ⟨by omega,ht,fun _ => hf hlt⟩

theorem bit_drop (bits : Bits) (start j : ℕ) :
    bit (bits.drop start) j = bit bits (start+j) := by
  simp [bit,List.get?_drop,Nat.add_comm]

private theorem unary_of_prefix (s : Bits) (a c : ℕ) (hle : a ≤ s.length)
    (ht : ∀ j < a, bit s j = true) (hf : a < s.length → bit s a = false) :
    unaryField s c = if a < s.length then some (c+a,s.drop (a+1)) else none := by
  induction a generalizing s c with
  | zero =>
    cases s with
    | nil => simp [unaryField]
    | cons b s =>
      have hb : b = false := hf (by simp)
      subst b
      simp [unaryField]
  | succ a ih =>
    cases s with
    | nil => simp at hle
    | cons b s =>
      have hb : b = true := ht 0 (by omega)
      subst b
      have hl : a ≤ s.length := by simpa using hle
      have ht' : ∀ j < a, bit s j = true := by
        intro j hj
        exact ht (j+1) (by omega)
      have hf' : a < s.length → bit s a = false := by
        intro ha
        exact hf (by simpa using ha)
      rw [unaryField,ih s (c+1) hl ht' hf']
      simp only [List.length_cons,Nat.succ_lt_succ_iff,List.drop_succ_cons]
      rw [show c+1+a = c+(a+1) from by omega]

def unaryCount (s : Bits) (j : ℕ) : ℕ :=
  prefixOnes (fun i => bit s (j+i)) (s.length-j)

def unaryEnd (s : Bits) (j : ℕ) : ℕ :=
  let a := unaryCount s j
  if a < s.length-j then j+a+1 else s.length+1

theorem unaryCount_le (s : Bits) (j : ℕ) : unaryCount s j ≤ s.length-j :=
  (prefix_spec (fun i => bit s (j+i)) (s.length-j)).1

theorem unary_read (s : Bits) (j : ℕ) :
    unaryField (s.drop j) 0 =
      if unaryEnd s j ≤ s.length then some (unaryCount s j, s.drop (unaryEnd s j)) else none := by
  let t := s.drop j
  let a := unaryCount s j
  have ha := prefix_spec (fun i => bit s (j+i)) (s.length-j)
  change a ≤ s.length-j ∧ (∀ k < a, bit s (j+k) = true) ∧
    (a < s.length-j → bit s (j+a) = false) at ha
  have hl : t.length = s.length-j := List.length_drop j s
  have eq := unary_of_prefix t a 0 (by rw [hl]; exact ha.1)
    (fun k hk => (bit_drop s j k).trans (ha.2.1 k hk))
    (fun hk => (bit_drop s j a).trans (ha.2.2 (by simpa only [hl] using hk)))
  change unaryField t 0 = _
  rw [eq,hl]
  change (if a < s.length-j then some (0+a, t.drop (a+1)) else none) = _
  by_cases h : a < s.length-j
  · have le : j+a+1 ≤ s.length := by omega
    simp only [unaryEnd,show unaryCount s j = a from rfl,h,le,t,if_true,zero_add,
      List.drop_drop]
    rw [show (a+1)+j = j+a+1 from by omega]
  · simp [unaryEnd,show unaryCount s j = a from rfl,h]

end Grid.Register.RGuard
