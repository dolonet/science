import Grid.ApproxRunDNF

/-! A fixed finite lookup for the finitely many small arities. The
entries contain exact optima. The online procedure
only compares bit lists and copies the selected encoded DNF. -/
namespace Grid.ApproxRun
open Complexity

def binaryWords : ℕ → List (List Bool)
  | 0 => [[]]
  | j+1 => (binaryWords j).bind fun s => [false::s,true::s]

theorem binaryWords_complete (bits : List Bool) : bits ∈ binaryWords bits.length := by
  induction bits with
  | nil => simp [binaryWords]
  | cons b bits ih =>
    rw [List.length_cons,binaryWords]
    exact List.mem_bind.mpr ⟨bits,ih,by cases b <;> simp⟩

def keys (cap : ℕ) : List (List Bool) :=
  (List.range cap).bind (fun j => binaryWords (2^j))

theorem small_key (cap : ℕ) (T : Truth) (h : T.arity < cap) : T.bits ∈ keys cap := by
  apply List.mem_bind.mpr
  refine ⟨T.arity,List.mem_range.mpr h,?_⟩
  rw [← T.full]
  exact binaryWords_complete _

abbrev Catalogue := List (List Bool × List Bool)

def sameBits : List Bool → List Bool → Bool × ℕ
  | [], [] => (true,1)
  | a::as,b::bs =>
    if a = b then let z := sameBits as bs; (z.1,z.2+1)
    else (false,1)
  | _, _ => (false,1)

theorem sameBits_value (a b : List Bool) : (sameBits a b).1 = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [sameBits]
  | cons x a ih =>
    cases b with
    | nil => simp [sameBits]
    | cons y b =>
      by_cases h : x = y
      · simp [sameBits,h,ih]
      · simp [sameBits,h]

theorem sameBits_cost (a b : List Bool) : (sameBits a b).2 ≤ a.length+1 := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => exact Nat.succ_le_succ (Nat.zero_le _)
    | cons y b =>
      unfold sameBits
      split
      · exact Nat.succ_le_succ (ih b)
      · exact Nat.succ_le_succ (Nat.zero_le _)

def lookup (bits : List Bool) : Catalogue → Option (List Bool) × ℕ
  | [] => (none,1)
  | (key,out)::xs =>
    let cmp := sameBits bits key
    if cmp.1 then (some out,cmp.2+out.length+2)
    else let tail := lookup bits xs; (tail.1,cmp.2+tail.2+2)

theorem lookup_generated (f : List Bool → List Bool) (bits : List Bool) (xs : List (List Bool))
    (h : bits ∈ xs) :
    (lookup bits (xs.map (fun k => (k,f k)))).1 = some (f bits) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    simp only [List.map_cons,lookup]
    by_cases he : bits = a
    · rw [if_pos ((sameBits_value ..).mpr he),he]
    · have h_no : ¬ (sameBits bits a).1 = true := fun hh => he ((sameBits_value ..).mp hh)
      rw [if_neg h_no]
      exact ih ((List.mem_cons.mp h).resolve_left he)

def tableVolume (C : Catalogue) : ℕ := (C.map (fun r => r.2.length)).sum

def lookupCharge (C : Catalogue) (L : ℕ) := C.length*(L+3)+tableVolume C+1

theorem lookup_cost (bits : List Bool) (C : Catalogue) :
    (lookup bits C).2 ≤ lookupCharge C bits.length := by
  induction C with
  | nil => simp [lookup,lookupCharge,tableVolume]
  | cons a C ih =>
    obtain ⟨b,v⟩ := a
    have hc := sameBits_cost bits b
    simp only [lookup,lookupCharge,tableVolume,List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
      at ih ⊢
    split <;> dsimp only <;> omega

def ExactOn (cap : ℕ) (C : Catalogue) : Prop :=
  ∀ T : Truth, T.arity < cap →
    ∃ bits, (lookup T.bits C).1 = some bits ∧ Printed T bits (Row.dnfOpt T.meaning)

end Grid.ApproxRun
