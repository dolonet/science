import AtJohnson
import CheckLists

/-! Executable padding and Boolean cells for the D.1 line grid. -/
namespace DG285.Plane
open Grid Andreev Andreev.Projection
open scoped BigOperators

/-- An ordered enumeration of the extension field supplies the tie-breaking order
for the padding rows and the order for materializing the matrix. -/
structure Enumeration (K : Type) where
  elements : List K
  nodup : elements.Nodup
  complete : ∀ x : K, x ∈ elements

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]
    [DecidableEq F] [DecidableEq K] {s n k : ℕ}

private def isGridRow (t : Tower F K) (x : K) : Bool :=
  decide (∃ a b : F, x = t.pt a b)

private theorem isGridRow_correct (t : Tower F K) (x : K) :
    isGridRow t x = true ↔ x ∈ rows t := by
  rw [isGridRow, decide_eq_true_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    exact pt_mem t a b
  · intro hx
    obtain ⟨⟨a, b⟩, _, he⟩ := Finset.mem_map.mp hx
    exact ⟨a, b, he.symm⟩

private def freeRows (t : Tower F K) (e : Enumeration K) : List K :=
  e.elements.filter (fun x => !isGridRow t x)

private theorem freeRows_nodup (t : Tower F K) (e : Enumeration K) :
    (freeRows t e).Nodup :=
  List.Nodup.sublist (List.filter_sublist _) e.nodup

private theorem mem_freeRows (t : Tower F K) (e : Enumeration K) (x : K) :
    x ∈ freeRows t e ↔ x ∉ rows t := by
  simp [freeRows, List.mem_filter, e.complete, ← isGridRow_correct t]

/-- Select the first k - D field elements outside the retained grid. -/
def paddingRows (t : Tower F K) (e : Enumeration K) (k : ℕ) (s : ℕ) : Finset K :=
  ⟨↑((freeRows t e).take (k - D F s)),
    Multiset.coe_nodup.mpr (List.Nodup.sublist (List.take_sublist _ _) (freeRows_nodup t e))⟩

private theorem mem_paddingRows (t : Tower F K) (e : Enumeration K) (x : K) :
    x ∈ paddingRows t e k s ↔ x ∈ (freeRows t e).take (k - D F s) :=
  Finset.mem_mk.trans Multiset.mem_coe

theorem paddingRows_disjoint (t : Tower F K) (e : Enumeration K) :
    Disjoint (rows t) (paddingRows t e k s) := by
  apply Finset.disjoint_left.mpr
  intro x hx hz
  exact (mem_freeRows t e x).mp (List.mem_of_mem_take ((mem_paddingRows t e x).mp hz)) hx

private theorem freeRows_length (t : Tower F K) (e : Enumeration K) :
    (freeRows t e).length = Fintype.card K - (rows t).card := by
  have hset : (freeRows t e).toFinset = Finset.univ \ rows t := by
    ext x
    simp [mem_freeRows]
  rw [← List.toFinset_card_of_nodup (freeRows_nodup t e), hset,
      Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]

theorem paddingRows_card (t : Tower F K) (e : Enumeration K)
    (h : Room F K s k) : (paddingRows t e k s).card = k - D F s := by
  unfold paddingRows
  rw [Finset.card_mk, Multiset.coe_card, List.length_take, freeRows_length, rows_card,
    min_eq_left h.2.2]

variable (t : Tower F K) (z : Scheme F s) (c : Circuit n s) (e : Enumeration K)

/-- The cell evaluator of the executable D.1 table. -/
def gridCell (k : ℕ) (x y : K) : Bool :=
  checkPaddedRow t z c (paddingRows t e k s) x y

/-- Compute the entire matrix. The two axes use the same explicit order, and
the padding is computed once before mapping over the cells. -/
def gridMatrix (k : ℕ) : List (List Bool) :=
  let Z := paddingRows t e k s
  e.elements.map (fun x => e.elements.map (checkPaddedRow t z c Z x))

theorem gridMatrix_eq (k : ℕ) :
    gridMatrix t z c e k = e.elements.map (fun x => e.elements.map (gridCell t z c e k x)) :=
  rfl

theorem enumeration_length : e.elements.length = Fintype.card K := by
  let E : Finset K := ⟨↑e.elements, Multiset.coe_nodup.mpr e.nodup⟩
  have he : E = Finset.univ := by ext x; simp [E, e.complete]
  rw [← Multiset.coe_card, ← Finset.card_mk (nodup := Multiset.coe_nodup.mpr e.nodup)]
  exact congrArg Finset.card he

theorem gridMatrix_shape (k : ℕ) :
    (gridMatrix t z c e k).length = Fintype.card K ∧
    ∀ row ∈ gridMatrix t z c e k, row.length = Fintype.card K := by
  constructor
  · simp [gridMatrix, enumeration_length e]
  · intro row hrow
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hrow
    simp [enumeration_length e]

/-- Materialization performs one Boolean cell evaluation per ordered pair of
field elements. This counts cells, independently of the cost within a cell. -/
theorem gridMatrix_cell_count (k : ℕ) :
    (gridMatrix t z c e k).join.length = (Fintype.card K)^2 := by
  simp [gridMatrix, List.length_join, List.map_map, Function.comp_def, List.map_const',
    List.sum_replicate, enumeration_length e, pow_two]

private def Enumeration.first (e : Enumeration F) {m : ℕ}
    (hm : m ≤ e.elements.length) : Fin m ↪ F where
  toFun i := e.elements.get ⟨i.val, i.isLt.trans_le hm⟩
  inj' := by
    intro i j h
    exact Fin.ext (congrArg (fun x : Fin e.elements.length => x.val) (e.nodup.get_inj_iff.mp h))

private def bitIndex : Bool ↪ Fin 2 where
  toFun b := if b then 1 else 0
  inj' := by
    intro x y
    cases x <;> cases y <;> decide

private instance : DecidableEq Record
  | ⟨l, r, v⟩, ⟨l', r', v'⟩ =>
      decidable_of_iff (l = l' ∧ r = r' ∧ v = v') (by simp only [Record.mk.injEq])

private def recordIndex : Record ↪ Fin 8 where
  toFun r := ⟨(if r.left then 4 else 0) + (if r.right then 2 else 0) +
    (if r.result then 1 else 0), by
    obtain ⟨l, r, v⟩ := r
    cases l <;> cases r <;> cases v <;> decide⟩
  inj' := by
    rintro ⟨l, r, v⟩ ⟨l', r', v'⟩
    cases l <;> cases r <;> cases v <;> cases l' <;> cases r' <;> cases v' <;> decide

/-- The first s base-field elements provide both line enumerations.
The first two and eight elements supply the bit and record codes. -/
def schemeFromEnumeration (e : Enumeration F) (c : Circuit n s)
    (big : 8 * (s - 1) < Fintype.card F) : Scheme F s := by
  have hs := size_ge_two c
  have he := enumeration_length e
  have hline : s ≤ e.elements.length := by omega
  have hbit : 2 ≤ e.elements.length := by omega
  have hrecord : 8 ≤ e.elements.length := by omega
  exact ⟨e.first hline, e.first hline, bitIndex.trans (e.first hbit),
    recordIndex.trans (e.first hrecord)⟩

/-- The semantic representation uses exactly the deterministically selected
padding of gridCell. Its equivalence may use classical reasoning. -/
noncomputable def gridResult (h : Room F K s k) : Result K c k := by
  have hs : 0 < s := lt_of_lt_of_le Nat.zero_lt_two (size_ge_two c)
  let Z := paddingRows t e k s
  let A := raw t z c hs h.1
  have hd : Disjoint (rows t) Z := paddingRows_disjoint t e
  have hcap : Z.card + D F s = k := by
    rw [paddingRows_card t e h, Nat.sub_add_cancel h.2.1]
  exact hcap ▸ (⟨Bridge.assemble A Z hd (solutions c) (solutions_read c),
    fun _ _ => rfl, rfl, padded_symbols t z c hs h.1 Z hd⟩ :
    Result K c (Z.card + D F s))

theorem gridCell_correct (h : Room F K s k) (x y : K) :
    gridCell t z c e k x y = true ↔ (gridResult t z c e h).rep.marked x y := by
  have hcast (m : ℕ) (r : Result K c m) (hm : m = k) :
      (hm ▸ r : Result K c k).rep.marked x y ↔ r.rep.marked x y := by
    subst m
    rfl
  unfold gridCell gridResult
  apply (checkPaddedRow_correct t z c _ x y).trans
  dsimp only
  rw [(hcast _ _ _)]
  rfl

/-- The selected grid point for an input bit. -/
def gridAddress (i : Fin n) : K :=
  t.pt (z.A (c.input i)) (z.B (c.input i))

/-- Read the bit after removing the padding multiplier at a data row. -/
def gridRead (k : ℕ) (i : Fin n) (y : K) : Bool :=
  let x := gridAddress t z c i
  let scale := ∏ w ∈ paddingRows t e k s, (x - w)
  decide (∃ v : F, y / scale = t.pair (z.bit true) v)

theorem gridResult_address (h : Room F K s k) (i : Fin n) :
    (gridResult t z c e h).rep.address i = gridAddress t z c i := by
  have hc (m : ℕ) (r : Result K c m) (hm : m = k) :
      (hm ▸ r : Result K c k).rep.address i = r.rep.address i := by
    subst m
    rfl
  unfold gridResult
  dsimp only
  rw [hc]
  rfl

theorem gridResult_read (h : Room F K s k) (i : Fin n) (y : K) :
    (gridResult t z c e h).rep.read i y = gridRead t z c e k i y := by
  have hc (m : ℕ) (r : Result K c m) (hm : m = k) :
      (hm ▸ r : Result K c k).rep.read i y = r.rep.read i y := by
    subst m
    rfl
  unfold gridResult
  dsimp only
  rw [hc]
  change readBit t z (y / (rootProduct (paddingRows t e k s)).eval (gridAddress t z c i)) = _
  have hscale : (rootProduct (paddingRows t e k s)).eval (gridAddress t z c i) =
      ∏ w ∈ paddingRows t e k s, (gridAddress t z c i - w) := by
    simp [rootProduct, Polynomial.eval_prod]
  rw [hscale]
  unfold readBit gridRead
  split <;> simp_all

/-- Each data row of the Boolean table has two symbols, read as the
corresponding bits by the executable reader. -/
theorem grid_symbols (h : Room F K s k) (i : Fin n) :
    ∃ sym : Bool ↪ K,
      (∀ y, gridCell t z c e k (gridAddress t z c i) y = true ↔ ∃ b, y = sym b) ∧
      ∀ b, gridRead t z c e k i (sym b) = b := by
  obtain ⟨sym, hm, hr⟩ := (gridResult t z c e h).singleton i
  refine ⟨sym, fun y => ?_, fun b => ?_⟩
  · rw [gridCell_correct t z c e h, ← gridResult_address t z c e h i]
    exact hm y
  · rw [← gridResult_read t z c e h]
    exact hr b

/-- The substitution uses the same Boolean cells as gridMatrix. -/
def gridWeight {S : Type*} [Zero S] [One S] (k : ℕ) (weight : Fin n → Bool → S)
    (x y : K) : S :=
  if gridCell t z c e k x y then
    match (List.finRange n).find? (fun i => decide (gridAddress t z c i = x)) with
    | some i => weight i (gridRead t z c e k i y)
    | none => 1
  else 0

theorem gridWeight_correct {S : Type*} [Zero S] [One S]
    (h : Room F K s k) (weight : Fin n → Bool → S) (x y : K) :
    gridWeight t z c e k weight x y = (gridResult t z c e h).rep.cellWeight weight x y := by
  unfold gridWeight
  by_cases hb : gridCell t z c e k x y = true
  · rw [if_pos hb]
    have hm := (gridCell_correct t z c e h x y).mp hb
    split
    · rename_i i hi
      have hei := List.find?_some hi
      have ha : gridAddress t z c i = x := (decide_eq_true_iff _).mp hei
      have hr := (gridResult_address t z c e h i).trans ha
      rw [← gridResult_read t z c e h, ← hr]
      rw [← hr] at hm
      exact (Representation.cellWeight_marked_address _ weight i hm).symm
    · rename_i hi
      apply (Representation.cellWeight_marked_other _ weight hm _).symm
      rintro ⟨i, he⟩
      have ha := (gridResult_address t z c e h i).symm.trans he
      exact List.find?_eq_none.mp hi i (List.mem_finRange i) ((decide_eq_true_iff _).mpr ha)
  · rw [if_neg hb]
    exact (Representation.cellWeight_unmarked _ weight (fun hm =>
      hb ((gridCell_correct t z c e h x y).mpr hm))).symm

open scoped Classical
attribute [local instance] boundedPolynomialFintype

/-- Fitting polynomials of the executable table correspond exactly to accepting inputs. -/
noncomputable def gridEquiv (h : Room F K s k) :
    {p : BoundedPolynomial K k // ∀ x, gridCell t z c e k x (p.val.eval x) = true} ≃
      {x // accepted c x} :=
  (Equiv.subtypeEquiv (Equiv.refl _) (by
    intro p
    exact forall_congr' (fun x => gridCell_correct t z c e h x (p.val.eval x)))).trans
    (exactEquiv c (gridResult t z c e h))

theorem grid_exists_iff (h : Room F K s k) :
    (∃ p : BoundedPolynomial K k, ∀ x, gridCell t z c e k x (p.val.eval x) = true) ↔
      ∃ x, accepted c x := by
  simpa only [nonempty_subtype] using (gridEquiv t z c e h).nonempty_congr

theorem grid_solution_count (h : Room F K s k) :
    Fintype.card {p : BoundedPolynomial K k // ∀ x, gridCell t z c e k x (p.val.eval x) = true} =
    Fintype.card {x // accepted c x} :=
  Fintype.card_congr (gridEquiv t z c e h)

theorem grid_projection (h : Room F K s k)
    {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) :
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ)
      (fun cell => gridWeight t z c e k
        (fun i b => MvPolynomial.X (i,b)) cell.1 cell.2)
      (nisanWigderson K R k) =
    ∑ x : {x // accepted c x}, ∏ i,
      (MvPolynomial.X (i,x.val i) : MvPolynomial (Fin n × Bool) S) := by
  simp only [gridWeight_correct t z c e h]
  let a := gridResult t z c e h
  have hh := nisanWigderson_projection a.rep a.onPoly φ
  rw [a.onBits] at hh
  exact hh

/-- The maximal strict integer cutoff applies to the same executable table. -/
theorem grid_at_johnson (a : Parameters F K s) :
    let k := johnson (Fintype.card K)
    (strictCap (Fintype.card K) k ∧ ∀ d, strictCap (Fintype.card K) d → d ≤ k) ∧
    (∀ i, ∃ sym : Bool ↪ K,
      (∀ y, gridCell t z c e k (gridAddress t z c i) y = true ↔ ∃ b, y = sym b) ∧
      ∀ b, gridRead t z c e k i (sym b) = b) ∧
    ((∃ p : Deg K, ∀ x, gridCell t z c e k x (p.val.eval x) = true) ↔
      ∃ x, accepted c x) ∧
    Fintype.card {p : Deg K // ∀ x, gridCell t z c e k x (p.val.eval x) = true} =
      Fintype.card {x // accepted c x} ∧
    ∀ (R S : Type) [CommSemiring R] [CommSemiring S] (φ : R →+* S),
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ)
        (fun cell => gridWeight t z c e k
          (fun i b => MvPolynomial.X (i,b)) cell.1 cell.2)
        (nisanWigderson K R k) =
      ∑ x : {x // accepted c x}, ∏ i,
        (MvPolynomial.X (i,x.val i) : MvPolynomial (Fin n × Bool) S) := by
  refine ⟨maximal Fintype.one_lt_card, grid_symbols t z c e a.room,
    grid_exists_iff t z c e a.room, grid_solution_count t z c e a.room, ?_⟩
  intro R S _ _ φ
  exact grid_projection t z c e a.room φ

#print axioms schemeFromEnumeration
#print axioms grid_at_johnson
#print axioms paddingRows
#print axioms gridCell
#print axioms gridMatrix
#print axioms gridRead
#print axioms grid_symbols
#print axioms gridWeight
#print axioms gridCell_correct
#print axioms grid_exists_iff
#print axioms grid_solution_count
#print axioms grid_projection

end DG285.Plane
