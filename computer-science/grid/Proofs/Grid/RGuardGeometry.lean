import Grid.RGuardPoints

/-! Check positivity and pairwise distinctness by rescanning the
coordinate words. Multiply axis maxima with an explicit saturation
threshold rather than storing the full product of malformed sides. -/
namespace Grid.Register.RGuard

open RectReader Finset
open Physical.Direct (scanAll all_spec)
variable {ι : Type} {C : Context ι} {n b : ι → ℕ}

def productScan (f : ℕ → ℕ) (cap n : ℕ) :=
  iterate (fun j a => min (cap+1) (a * f j)) 1 n

theorem productScan_code (hn : Have C n) (hb : Have C b)
    {f : ι → ℕ → ℕ} (hf : ∀ (v : ι → ℕ → ℕ),
      Have (frame C n v) (fun z => f z.1 z.2.val)) :
    Have C (fun i => productScan (f i) (b i) (n i)) := by
  let v (i : ι) := productScan (f i) (b i)
  have cap := hb.add (Have.const 1)
  exact hn.loop cap v (Have.const 1) ((cap.inFrame n v).min ((current C n v).mul (hf v)))
    (fun i j _ => min_le_left ..)

theorem productScan_eq (f : ℕ → ℕ) (c n : ℕ) (hp : ∀ i < n, 0 < f i) :
    productScan f c n = min (c+1) (∏ j ∈ range n, f j) := by
  induction n with
  | zero => simp [productScan,iterate]
  | succ n ih =>
    change min (c+1) (productScan f c n * f n) = _
    rw [ih (fun i hi => hp i (by omega)),prod_range_succ]
    by_cases h : (∏ j ∈ range n, f j) ≤ c+1
    · rw [min_eq_right h]
    · have hpos := hp n (by omega)
      have hcap : c+1 ≤ (c+1)*f n := Nat.le_mul_of_pos_right _ hpos
      have hcap' : c+1 ≤ (∏ j ∈ range n, f j)*f n :=
        (by omega : c+1 ≤ ∏ j ∈ range n, f j).trans (Nat.le_mul_of_pos_right _ hpos)
      rw [min_eq_left (by omega : c+1 ≤ ∏ j ∈ range n, f j),min_eq_left hcap,min_eq_left hcap']

def positive (s : Bits) : Bool :=
  scanAll (fun r => scanAll (fun j => decide (0 < pointAt s r j)) (layout s).dimension) (layout s).cells

def distinct (s : Bits) : Bool :=
  scanAll (fun r => scanAll (fun t => !(scanAll (fun j => decide (pointAt s r j = pointAt s t j))
    (layout s).dimension)) r) (layout s).cells

def maximum (s : Bits) (j : ℕ) := maxScan (fun r => pointAt s r j) (layout s).cells

def geometry (s : Bits) : Bool := positive s && distinct s &&
  decide (productScan (maximum s) (layout s).cells (layout s).dimension = (layout s).cells)

theorem positive_code : Test C (fun i => positive (C i).input) := by
  refine scanAll_code cells_code (fun v => ?_)
  refine scanAll_code (dimension_code.inFrame _ v) (fun u => ?_)
  exact (Have.const 0).lt (pointAt_code ((counter C _ v).inFrame _ u) (counter _ _ u))

theorem distinct_code : Test C (fun i => distinct (C i).input) := by
  refine scanAll_code cells_code (fun v => ?_)
  let c1 := frame C (fun i => (layout (C i).input).cells) v
  have hr : Have c1 (fun i => i.2.val) := counter C _ v
  refine scanAll_code hr (fun u => Test.not ?_)
  let n2 : (Σ i, Fin (layout (C i).input).cells) → ℕ := fun i => i.2.val
  let c2 := frame c1 n2 u
  have ht : Have c2 (fun i => i.2.val) := counter c1 n2 u
  have hd := ((dimension_code (C:=C)).inFrame (fun i => (layout (C i).input).cells) v).inFrame n2 u
  refine scanAll_code hd (fun a => ?_)
  let k : (Σ j : (Σ i, Fin (layout (C i).input).cells), Fin j.2.val) → ℕ :=
    fun i => (layout (C i.1.1).input).dimension
  have hj := counter c2 k a
  exact (pointAt_code ((hr.inFrame n2 u).inFrame k a) hj).eq (pointAt_code (ht.inFrame k a) hj)

theorem maximum_code {j : ι → ℕ} (hj : Have C j) : Have C (fun i => maximum (C i).input (j i)) :=
  maxScan_code cells_code wordCap_code (fun v => pointAt_code (counter C _ v) (hj.inFrame _ v))
    (fun i r _ => pointAt_le (C i).input r (j i))

theorem geometry_code : Test C (fun i => geometry (C i).input) :=
  (positive_code.and distinct_code).and ((productScan_code dimension_code cells_code
    (fun v => maximum_code (counter C _ v))).eq cells_code)

theorem geometry_eq (s : Bits) (hm : 0 < (layout s).cells)
    (hw : (layout s).digitWidth ≤ (s.length+2).size) :
    geometry s = rectangleOK (layout s) (s.drop (pointsStart s)) := by
  have hae : maximum s = axisMaximum (layout s) (s.drop (pointsStart s)) := by
    funext j
    simp only [maximum,axisMaximum,pointAt_eq s _ _ hw,maxScan_eq]
  simp only [geometry,positive,distinct,rectangleOK,positivePoints,pointDistinct,
    pointAt_eq s _ _ hw,hae]
  let h := layout s
  let bits := s.drop (pointsStart s)
  let f := axisMaximum h bits
  let pt := scanAll (fun r => scanAll (fun j => decide (0 < pointValue h bits r j)) h.dimension) h.cells
  change (pt && _ && decide (productScan f h.cells h.dimension = h.cells)) =
    (pt && _ && decide (productFits f h.cells h.dimension 1 = some h.cells))
  by_cases hp : pt = true
  · have hpos : ∀ j < h.dimension, 0 < f j := by
      intro j hj
      have H := (all_spec _ _).mp ((all_spec _ _).mp hp 0 hm) j hj
      have H' := of_decide_eq_true H
      exact H'.trans_le (point_le_maximum h bits j 0 hm)
    rw [productScan_eq _ _ _ hpos,productFits_eq _ _ _ _ hpos,one_mul]
    by_cases he : (∏ j ∈ range h.dimension, f j) ≤ h.cells
    · rw [if_pos he,min_eq_right (he.trans (Nat.le_succ _))]
      simp
    · rw [if_neg he,min_eq_left (by omega)]
      simp
  · have hp' : pt = false := Bool.eq_false_iff.mpr hp
    simp [hp']

end Grid.Register.RGuard
