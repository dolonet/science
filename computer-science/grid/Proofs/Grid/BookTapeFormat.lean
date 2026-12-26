import Grid.PhysicalBook

/-! Binary inputs for the address-based scans. The unary header contains the
size bound, term count, dimension, cell count and coordinate width. Point
fields use ScanDigits unchanged. A term marker is followed by two tagged
sign lists, each carrying a length and its original sequence of cell
indices. Integers in a sign list have the common reference width. -/
namespace Grid.BookTape
open Grid.Physical Grid.ScanDigits Grid.Scan Grid.Succinct Grid.SuccinctCost

abbrev RawRow (m : ℕ) := List (Fin m) × List (Fin m)

def referenceWidth (B : ℕ) : ℕ := (B+2).size

def references (w : ℕ) {m : ℕ} (a : List (Fin m)) : List Bool :=
  (a.map (fun j => encode w j.val)).join

@[simp] theorem references_length (w : ℕ) {m : ℕ} (a : List (Fin m)) :
    (references w a).length = a.length * w := by
  unfold references
  rw [join_length_uniform, List.length_map]
  intro t ht
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
  exact encode_length ..

def sideBits (w : ℕ) {m : ℕ} (tag : Bool) (a : List (Fin m)) : List Bool :=
  tag :: (encode w a.length ++ references w a)

@[simp] theorem sideBits_length (w : ℕ) {m : ℕ} (tag : Bool) (a : List (Fin m)) :
    (sideBits w tag a).length = 1 + w + a.length*w := by
  simp [sideBits, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def rowBits (w : ℕ) {m : ℕ} (a : RawRow m) : List Bool :=
  true :: (sideBits w false a.1 ++ sideBits w true a.2)

@[simp] theorem rowBits_length (w : ℕ) {m : ℕ} (a : RawRow m) :
    (rowBits w a).length = 1 + (1 + w + a.1.length*w) + (1 + w + a.2.length*w) := by
  simp [rowBits, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def rowTape (w : ℕ) {m : ℕ} (rows : List (RawRow m)) : List Bool :=
  (rows.map (rowBits w)).join

@[simp] theorem rowTape_cons (w : ℕ) {m : ℕ} (a : RawRow m) (t : List (RawRow m)) :
    rowTape w (a::t) = rowBits w a ++ rowTape w t := rfl

def headers (B terms d m w : ℕ) := unary B ++ unary terms ++ ScanDigits.header d m w

theorem headers_length (B terms d m w : ℕ) :
    (headers B terms d m w).length = B+terms+d+m+w+5 := by
  simp [headers, ScanDigits.header, unary, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def tape {d m : ℕ} (B N : ℕ) (ps : Fin m → Point d) (rows : List (RawRow m)) : List Bool :=
  headers B rows.length d m (width N) ++ pointBits N ps ++ rowTape (referenceWidth B) rows

theorem tape_layout {d m : ℕ} (B N : ℕ) (ps : Fin m → Point d) (rows : List (RawRow m)) :
    tape B N ps rows =
      unary B ++ unary rows.length ++ ScanDigits.inputBits N ps ++ rowTape (referenceWidth B) rows := by
  simp [tape, headers, ScanDigits.inputBits, List.append_assoc]

theorem tape_length {d m : ℕ} (B N : ℕ) (ps : Fin m → Point d) (rows : List (RawRow m)) :
    (tape B N ps rows).length = B+rows.length+d+m+width N+5 +
      m*(d*width N) + (rowTape (referenceWidth B) rows).length := by
  simp [tape, headers_length, Nat.add_assoc]

theorem input_bound {d m : ℕ} (B N : ℕ) (ps : Fin m → Point d) (rows : List (RawRow m)) :
    B ≤ (tape B N ps rows).length := by
  rw [tape_length]
  repeat' apply le_trans _ (Nat.le_add_right _ _)
  exact le_rfl

theorem rowTape_length_bound {w B m : ℕ} (rows : List (RawRow m))
    (h : ∀ a ∈ rows, a.1.length ≤ B ∧ a.2.length ≤ B) :
    (rowTape w rows).length ≤ rows.length * (3+2*w+2*B*w) := by
  induction rows with
  | nil => simp [rowTape]
  | cons a t ih =>
    obtain ⟨hp, hn⟩ := h a (by simp)
    have h₁ := Nat.mul_le_mul_right w hp
    have h₂ := Nat.mul_le_mul_right w hn
    have h₃ := ih (fun x hx => h x (by simp [hx]))
    rw [rowTape_cons, List.length_append, rowBits_length, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm (t.length * _) _]
    apply Nat.add_le_add _ h₃
    rw [show 2*B*w = 2*(B*w) by ring]
    omega

variable {d B : ℕ} {X : Finset ((Fin d → ℤ))}
variable {l : List (Raw (Fin d) B)} {D : Tape X l}

def bookRows (F : Book D) : List (RawRow X.card) :=
  List.ofFn (fun i => (F.row i .pos, F.row i .neg))

@[simp] theorem bookRows_length (F : Book D) : (bookRows F).length = l.length := by
  simp [bookRows]

theorem bookRows_at (F : Book D) (i : Fin l.length) :
    (bookRows F).get (Fin.cast (bookRows_length F).symm i) =
      (F.row i .pos, F.row i .neg) := by
  simp [bookRows, List.get_ofFn]

theorem bookRows_sizes (F : Book D) :
    ∀ a ∈ bookRows F, a.1.length ≤ B ∧ a.2.length ≤ B := by
  intro a ha
  obtain ⟨i,rfl⟩ := (List.mem_ofFn _ _).mp ha
  exact ⟨F.length i .pos, F.length i .neg⟩

def bookTape (F : Book D) : List Bool :=
  tape B X.card (coords D) (bookRows F)

theorem bookTape_bound (F : Book D) : B ≤ (bookTape F).length :=
  input_bound ..

theorem bookTape_size (F : Book D) :
    (bookTape F).length ≤ B+l.length+d+X.card+width X.card+5 +
      X.card*(d*width X.card) + l.length*(3+2*referenceWidth B+2*B*referenceWidth B) := by
  rw [bookTape, tape_length, bookRows_length]
  exact Nat.add_le_add_left (by
    simpa only [bookRows_length] using rowTape_length_bound (w := referenceWidth B)
      (bookRows F) (bookRows_sizes F)) _

end Grid.BookTape
