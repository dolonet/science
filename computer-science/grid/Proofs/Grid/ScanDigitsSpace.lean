import Grid.ScanDigitsSums

/-! Framing counts dimensions even when all side lengths are one. Work strings
are measured in binary; the read-only input cursor and input are separate. -/
namespace Grid.ScanDigits

def unary (j : ℕ) : List Bool := List.replicate j true ++ [false]

def header (d m w : ℕ) : List Bool := unary d ++ unary m ++ unary w

def inputBits {d m : ℕ} (N : ℕ) (p : Fin m → Point d) : List Bool :=
  header d m (width N) ++ pointBits N p

@[simp] theorem inputBits_length {d m : ℕ} (N : ℕ) (p : Fin m → Point d) :
    (inputBits N p).length = (d + 1) + (m + 1) + (width N + 1) + (pointBits N p).length := by
  simp [inputBits, header, unary, Nat.add_assoc]
  omega

/-- Open one unary field and leave the input cursor after its delimiter. -/
def readUnary : List Bool → ℕ → ℕ × List Bool
  | [], seen => (seen, [])
  | false :: rest, seen => (seen, rest)
  | true :: rest, seen => readUnary rest (seen + 1)

theorem readUnary_correct (j seen : ℕ) (rest : List Bool) :
    readUnary (unary j ++ rest) seen = (seen + j, rest) := by
  induction j generalizing seen with
  | zero => rfl
  | succ j ih =>
    simp only [unary, List.replicate_succ, List.cons_append, readUnary]
    change readUnary (unary j ++ rest) (seen + 1) = (seen + (j + 1), rest)
    rw [ih]
    simp [Nat.add_comm, Nat.add_left_comm]

def readHeader (bits : List Bool) : ℕ × ℕ × ℕ × List Bool :=
  let (d, l) := readUnary bits 0
  let (m, l) := readUnary l 0
  let (w, l) := readUnary l 0
  (d, m, w, l)

theorem readHeader_correct {d m : ℕ} (N : ℕ) (p : Fin m → Point d) :
    readHeader (inputBits N p) = (d, m, width N, pointBits N p) := by
  simp [readHeader, inputBits, header, List.append_assoc, readUnary_correct]

/-- The semantics of accessing a coordinate at the raw tape origin agree
with accessing it from the payload origin after the initial header pass. -/
theorem framed_coordinate {d m N : ℕ} (p : Fin m → Point d) (r : Fin m) (i : Fin d) :
    (access (inputBits N p) ((header d m (width N)).length + offset N r i) (width N)).value =
      (coordinate N (pointBits N p) r i).value := by
  simp only [coordinate, access_value, inputBits]
  rw [List.drop_append_eq_append_drop, List.drop_eq_nil_of_le (Nat.le_add_right ..),
    List.nil_append, Nat.add_sub_cancel_left]

theorem input_dimensions {d m : ℕ} (N : ℕ) (p : Fin m → Point d) :
    d ≤ (inputBits N p).length ∧ m ≤ (inputBits N p).length ∧
      width N ≤ (inputBits N p).length := by
  rw [inputBits_length]
  omega

theorem screen_card_le_rows {d m : ℕ} {n : Point d} {p : Fin m → Point d}
    (h : ∀ x ∈ screen n, ∃ r, p r = x) : (screen n).card ≤ m := by
  classical
  calc
    (screen n).card ≤ (Finset.univ.image p).card :=
      Finset.card_le_card fun x hx => by
        obtain ⟨r, hr⟩ := h x hx
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hr⟩
    _ ≤ m := Finset.card_image_le.trans (by simp)

theorem size_product (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  calc
    a * b ≤ a * 2 ^ b.size := Nat.mul_le_mul_left _ (Nat.lt_size_self _).le
    _ < 2 ^ a.size * 2 ^ b.size :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (by positivity)

theorem advance_registers {d m N : ℕ} (p : Fin m → Point d) (r : Fin m) (i : Fin d)
    (j : ℕ) (hj : j ≤ width N) :
    let M := (inputBits N p).length
    d.size ≤ M.size ∧ m.size ≤ M.size ∧ (width N).size ≤ M.size ∧
      r.val.size ≤ M.size ∧ i.val.size ≤ M.size ∧
      (d * width N).size ≤ M.size ∧
      (offset N r i).size ≤ M.size ∧ j.size ≤ M.size ∧
      (offset N r i + j).size ≤ M.size := by
  dsimp only
  have hd := input_dimensions N p
  have hL : (pointBits N p).length ≤ (inputBits N p).length := by
    rw [inputBits_length]
    omega
  have hR : d * width N ≤ (pointBits N p).length := by
    rw [pointBits_length]
    exact Nat.le_mul_of_pos_left _ (by have := r.isLt; omega)
  have h : offset N r i + width N ≤ (inputBits N p).length :=
    (offset_bound N r i).trans ((pointBits_length N p).symm.trans_le hL)
  refine ⟨Nat.size_le_size hd.1, Nat.size_le_size hd.2.1, Nat.size_le_size hd.2.2,
    Nat.size_le_size (r.isLt.le.trans hd.2.1), Nat.size_le_size (i.isLt.le.trans hd.1),
    Nat.size_le_size (hR.trans hL), Nat.size_le_size (by omega), Nat.size_le_size (by omega),
    Nat.size_le_size (by omega)⟩

theorem prefix_registers {d m N k : ℕ} {p : Fin m → Point d}
    (h : ∀ r i, 0 ≤ p r i ∧ p r i ≤ (N : ℤ)) (s t : List (SignedRow m))
    (hk : s.length + t.length ≤ k) (i : Fin d) (j : ℕ) :
    (sumRun N (pointBits N p) i ((s ++ t.map SignedRow.flip).take j)).total.natAbs.size + 1 ≤
      N.size + k.size + 1 := by
  let a := (s ++ t.map SignedRow.flip).take j
  have ha : a.length ≤ k := by
    simp only [a, List.length_take, List.length_append, List.length_map]
    exact le_trans (min_le_right ..) hk
  have ht : (sumRun N (pointBits N p) i a).total = atAxis p a i := by
    simpa only [sumRun, zero_add] using fold_total (fun r => h r i) a ⟨0, 0, 0⟩
  have hb : (atAxis p a i).natAbs ≤ k * N :=
    (axis_magnitude i (fun r => h r i) a).trans (Nat.mul_le_mul_right N ha)
  rw [ht]
  exact Nat.add_le_add_right ((Nat.size_le_size hb).trans (by
    simpa [Nat.add_comm] using size_product k N)) 1

theorem decoder_registers {d m N : ℕ} {p : Fin m → Point d} (r : Fin m) (i : Fin d)
    (h : 0 ≤ p r i ∧ p r i ≤ (N : ℤ)) (j : ℕ) (hj : j ≤ width N) :
    (access (pointBits N p) (offset N r i) j).value.size ≤ N.size :=
  Nat.size_le_size (coordinate_partial_bound r i h j hj)

theorem comparison_registers {d m N k : ℕ} (p : Fin m → Point d)
    (s t : List (SignedRow m)) (hk : s.length + t.length ≤ k) :
    let M := (inputBits N p).length
    let a := compare (d := d) N (pointBits N p) s t
    a.passes.size ≤ M.size + k.size ∧ a.moves.size ≤ 2 * M.size + k.size + 2 := by
  dsimp only
  let M := (inputBits N p).length
  have hd : d ≤ M := (input_dimensions N p).1
  have hL : (pointBits N p).length ≤ M := by
    rw [show M = (inputBits N p).length from rfl, inputBits_length]
    omega
  constructor
  · rw [compare_passes]
    exact (Nat.size_le_size (Nat.mul_le_mul hd hk)).trans (size_product M k)
  · have hb := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hd) hk) hL
    apply (Nat.size_le_size ((compare_moves N p s t).trans hb)).trans
    have h₁ := size_product (2 * M * k) M
    have h₂ := size_product (2 * M) k
    have h₃ := size_product 2 M
    have he : (2 : ℕ).size = 2 := by decide
    change (2 * M * k * M).size ≤ 2 * M.size + k.size + 2
    omega

/-- All input locations and mathematical values in a constant-arity
comparison fit logarithmically many bits in the explicitly listed grid. -/
theorem screen_comparison {d m k : ℕ} {n : Point d} {p : Fin m → Point d}
    (hn : ∀ i, 1 ≤ n i) (listed : ∀ x ∈ screen n, ∃ r, p r = x)
    (inside : ∀ r, p r ∈ screen n) (s t : List (SignedRow m)) (hk : s.length + t.length ≤ k) :
    let N := (screen n).card
    let M := (inputBits N p).length
    let a := compare (d := d) N (pointBits N p) s t
    (a.equal = true ↔ signedSum p s = signedSum p t) ∧
      a.passes = d * (s.length + t.length) ∧ a.moves ≤ 2 * d * k * M ∧
      a.passes.size ≤ M.size + k.size ∧ a.moves.size ≤ 2 * M.size + k.size + 2 ∧
      ∀ i : Fin d, ∀ j : ℕ,
        (sumRun N (pointBits N p) i ((s ++ t.map SignedRow.flip).take j)).total.natAbs.size + 1 ≤
          M.size + k.size + 1 := by
  dsimp only
  let N := (screen n).card
  let M := (inputBits N p).length
  have h : ∀ r i, 0 ≤ p r i ∧ p r i ≤ (N : ℤ) := fun r i =>
    screen_coordinate_bound hn (inside r) i
  have hL : (pointBits N p).length ≤ M := by
    rw [show M = (inputBits N p).length from rfl, inputBits_length]
    omega
  have hN : N ≤ M := (screen_card_le_rows listed).trans (input_dimensions N p).2.1
  have hbits := comparison_registers (N := N) p s t hk
  refine ⟨compare_correct h s t, compare_passes .., (compare_moves N p s t).trans ?_,
    hbits.1, hbits.2, fun i j => (prefix_registers h s t hk i j).trans ?_⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left (2 * d) hk) hL
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.size_le_size hN) k.size) 1

end Grid.ScanDigits
