import Grid.ScanDigitsSpace

/-! Running the comparison from the framed input. The public comparison uses
only the decoded width, row addresses and streamed bits. Accepted inputs
here are the serialized point lists of the geometry interface. -/
namespace Grid.ScanDigits

theorem coordinate_same_width {d m N N' : ℕ} (h : width N = width N')
    (l : List Bool) (r : Fin m) (i : Fin d) : coordinate N l r i = coordinate N' l r i := by
  simp [coordinate, offset, h]

theorem sumRun_same_width {d m N N' : ℕ} (h : width N = width N')
    (l : List Bool) (i : Fin d) (terms : List (SignedRow m)) :
    sumRun N l i terms = sumRun N' l i terms := by
  have he : foldStep (m := m) N l i = foldStep N' l i := by
    funext a r
    simp [foldStep, coordinate_same_width h]
  simp [sumRun, he]

theorem compare_same_width {d m N N' : ℕ} (h : width N = width N')
    (l : List Bool) (s t : List (SignedRow m)) :
    compare (d := d) N l s t = compare (d := d) N' l s t := by
  let terms := s ++ t.map SignedRow.flip
  have he : ∀ (j : ℕ) (hj : j ≤ d) (a : Comparison),
      scanAxes N l terms j hj a = scanAxes N' l terms j hj a := by
    intro j
    induction j with
    | zero => intro hj a; rfl
    | succ j ih =>
      intro hj a
      rw [scanAxes, scanAxes, sumRun_same_width h, ih]
  exact he d le_rfl _

/-- A number whose bit width is the supplied positive field width.
The comparison never uses the number's value itself. -/
def widthRepresentative (w : ℕ) : ℕ := 2 ^ (w - 1)

theorem width_widthRepresentative {w : ℕ} (hw : 0 < w) :
    width (widthRepresentative w) = w := by
  have hp : 0 < widthRepresentative w := by unfold widthRepresentative; positivity
  rw [width_eq_size hp, widthRepresentative, Nat.size_pow]
  omega

def compareInput {d m : ℕ} (bits : List Bool) (s t : List (SignedRow m)) : Option Comparison :=
  let (d', m', w, l) := readHeader bits
  if d' = d ∧ m' = m ∧ 0 < w then
    some (compare (d := d) (widthRepresentative w) l s t)
  else
    none

theorem compareInput_correct {d m N : ℕ} (p : Fin m → Point d) (s t : List (SignedRow m)) :
    compareInput (d := d) (inputBits N p) s t =
      some (compare (d := d) N (pointBits N p) s t) := by
  rw [compareInput, readHeader_correct]
  simp [width_pos, compare_same_width (width_widthRepresentative (width_pos N))]

def queryBits {m : ℕ} (terms : List (SignedRow m)) : List Bool :=
  terms.bind fun a => a.negative :: encode m.size a.row.val

theorem queryBits_length {m : ℕ} (terms : List (SignedRow m)) :
    (queryBits terms).length = terms.length * (m.size + 1) := by
  induction terms with
  | nil => simp [queryBits]
  | cons a terms ih =>
    change ((a.negative :: encode m.size a.row.val) ++ queryBits terms).length =
      (terms.length + 1) * (m.size + 1)
    rw [List.length_append, List.length_cons, encode_length, ih, Nat.add_mul, one_mul]
    omega

/-- At most sixteen address words cover the parsed layout, loop indices, and
the temporary registers for the field offset. At most two copies of the
fixed query list are live. The numeral register and the signed accumulator
are followed by one global and one local pair of measurement counters.
The last three bits hold the traversal and equality flags. -/
def workspaceBits {d m N : ℕ} (p : Fin m → Point d) (s t : List (SignedRow m))
    (i : Fin d) (r : Fin m) (j q : ℕ) : ℕ :=
  let M := (inputBits N p).length
  let comparison := compare (d := d) N (pointBits N p) s t
  16 * M.size + 2 * (queryBits (s ++ t.map SignedRow.flip)).length +
    (access (pointBits N p) (offset N r i) j).value.size +
    ((sumRun N (pointBits N p) i ((s ++ t.map SignedRow.flip).take q)).total.natAbs.size + 1) +
    2 * (comparison.passes.size + comparison.moves.size) + 3

theorem workspaceBits_bound {d m N k : ℕ} {p : Fin m → Point d}
    (h : ∀ r i, 0 ≤ p r i ∧ p r i ≤ (N : ℤ)) (hN : N ≤ (inputBits N p).length)
    (s t : List (SignedRow m)) (hk : s.length + t.length ≤ k)
    (i : Fin d) (r : Fin m) (j q : ℕ) (hj : j ≤ width N) :
    workspaceBits (N := N) p s t i r j q ≤
      (2 * k + 24) * (inputBits N p).length.size + 2 * k + 5 * k.size + 8 := by
  let M := (inputBits N p).length
  have hm := Nat.size_le_size (input_dimensions N p).2.1
  have hNs := Nat.size_le_size hN
  have hadd := decoder_registers r i (h r i) j hj
  have hsum := prefix_registers h s t hk i q
  obtain ⟨hpass, hmove⟩ := comparison_registers (N := N) p s t hk
  have hquery : (queryBits (s ++ t.map SignedRow.flip)).length ≤ k * (M.size + 1) := by
    rw [queryBits_length, List.length_append, List.length_map]
    exact Nat.mul_le_mul hk (Nat.add_le_add_right hm 1)
  unfold workspaceBits
  dsimp only
  change _ ≤ (2 * k + 24) * M.size + 2 * k + 5 * k.size + 8
  dsimp only [M] at hquery ⊢
  change (sumRun N (pointBits N p) i ((s ++ t.map SignedRow.flip).take q)).total.natAbs.size + 1 ≤
    N.size + k.size + 1 at hsum
  rw [Nat.add_mul, Nat.mul_assoc]
  rw [Nat.mul_add, Nat.mul_one] at hquery
  omega

end Grid.ScanDigits
