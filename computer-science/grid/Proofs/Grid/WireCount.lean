import Grid.WireFrame

/-! Indexed suffix scans. All reads below are single-address calls.
No input suffix is copied to compute a multiplicity or a conflict. -/
namespace Grid.Physical.Wire
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}

def describes (a : ℕ → ℕ) (xs : List (Fin j)) (k : ℕ) :=
  ∀ n (h : n < xs.length), a (k+n) = (xs.get ⟨n,h⟩).val

theorem desc_start (P : Port F) (z : Option (RawIndex l)) (s : Side) :
    describes (readVal P z s) (F.list z s) 0 :=
  fun i h => by rw [Nat.zero_add]; exact readVal_eq P z s i h

theorem desc_cons {a : ℕ → ℕ} {x : Fin j} {xs : List (Fin j)}
    (h : describes a (x::xs) k) : a k = x.val ∧ describes a xs (k+1) := by
  refine ⟨h 0 (Nat.succ_pos _),fun n hn => ?_⟩
  rw [show k+1+n = k+(n+1) by omega]
  exact h (n+1) (Nat.succ_lt_succ hn)

def contains (a : ℕ → ℕ) (v : ℕ) : ℕ → ℕ → Bool
  | _,0 => false
  | k,m+1 => decide (v = a k) || contains a v (k+1) m

def accumulate (a : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | c,_,0 => c
  | c,k,m+1 => accumulate a (if contains a (a k) (k+1) m then c else c+1) (k+1) m

def conflict (a c : ℕ → ℕ) (t : ℕ) : ℕ → ℕ → Bool
  | _,0 => true
  | k,m+1 => (!contains c (a k) 0 t) && conflict a c t (k+1) m

variable {a c : ℕ → ℕ} {xs ys : List (Fin j)}

theorem contains_eq (h : describes a xs k) (y : Fin j) :
    contains a y.val k xs.length = xs.any (fun x => decide (y = x)) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨he,ht⟩ := desc_cons h
    simp [contains,he,ih ht,Fin.ext_iff]

theorem accumulate_eq (h : describes a xs k) (v : ℕ) :
    accumulate a v k xs.length = countRefs v xs := by
  induction xs generalizing k v with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨he,ht⟩ := desc_cons h
    rw [List.length_cons,accumulate,he,contains_eq ht,ih ht,countRefs]

theorem conflict_eq (h : describes a xs k) (g : describes c ys 0) :
    conflict a c ys.length k xs.length =
      xs.all (fun x => ys.all (fun y => decide (x ≠ y))) := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨he,ht⟩ := desc_cons h
    rw [List.length_cons,conflict,he,contains_eq g,ih ht,List.all_cons]
    have heq : (!ys.any (fun y => decide (x = y))) =
        ys.all (fun y => decide (x ≠ y)) := by
      apply Bool.eq_iff_iff.mpr
      rw [bnot_true]
      simp [List.all_eq_true,List.any_eq_true]
    rw [heq]

def size (P : Port F) (u : Link X l) (s : Side) :=
  let z := originAt u s
  accumulate (readVal P z s) 0 0 (readLen P z s)

theorem size_eq (P : Port F) (u : Link X l) (s : Side) :
    size P u s = fieldSize F (view D u) s := by
  simp only [size,readLen_eq,accumulate_eq (desc_start P _ _),origin_eq D,fieldSize]

open BookTape

def rawLen (P : Port F) (t : Fin l.length) (s : Side) :=
  ((readSignLength P.bits t.val s).map ScanDigits.Access.value).getD 0

def rawVal (P : Port F) (t : Fin l.length) (s : Side) (j : ℕ) :=
  ((readRef P.bits t.val s j).map ScanDigits.Access.value).getD 0

def validTerm (P : Port F) (t : Fin l.length) :=
  conflict (rawVal P t .pos) (rawVal P t .neg) (rawLen P t .neg) 0 (rawLen P t .pos)

theorem valid_eq (P : Port F) (t : Fin l.length) : validTerm P t = keep F t := by
  have hh (s) : describes (rawVal P t s) (F.row t s) 0 := by
    intro i hi
    have H := book_ref F t s ⟨i,hi⟩
    dsimp only at H
    rw [rawVal,P.valid,Nat.zero_add,H]
    rfl
  have he (s) : rawLen P t s = (F.row t s).length := by
    rw [rawLen,P.valid,book_sign_length]; rfl
  rw [validTerm,he,he,conflict_eq (hh .pos) (hh .neg)]
  rfl

end Grid.Physical.Wire
