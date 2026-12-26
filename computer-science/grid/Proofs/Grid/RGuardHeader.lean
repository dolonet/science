import Grid.RGuardScan
import Grid.RegisterLoop

/-! Read the five unary header fields by repeated bounded input scans.
The end cursor `input.length + 1` is an absorbing failure value. -/
namespace Grid.Register.RGuard

open RectReader BookTape
variable {ι : Type} {C : Context ι} {p n : ι → ℕ}

theorem prefix_code (hn : Have C n)
    {f : ι → ℕ → Bool} (hf : ∀ (v : ι → ℕ → ℕ),
      Test (frame C n v) (fun z => f z.1 z.2.val)) :
    Have C (fun i => prefixOnes (f i) (n i)) := by
  let v (i : ι) := prefixOnes (f i)
  have hj := counter C n v
  have ha := current C n v
  refine hn.loop hn v (Have.const 0)
    (((hj.eq ha).and (hf v)).branch (ha.add (Have.const 1)) ha |>.congr ?_) ?_
  · intro j
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    rfl
  · intro i j h
    exact (prefix_spec (f i) (j+1)).1.trans h

theorem unaryCount_code (hp : Have C p) :
    Have C (fun i => unaryCount (C i).input (p i)) :=
  prefix_code (Have.length.sub hp) (fun v => (hp.inFrame _ v |>.add (counter C _ v)).input)

theorem unaryEnd_code (hp : Have C p) :
    Have C (fun i => unaryEnd (C i).input (p i)) := by
  have ha := unaryCount_code hp
  apply ((ha.lt (Have.length.sub hp)).branch (hp.add ha |>.add (Have.const 1))
    (Have.length.add (Have.const 1))).congr
  intro i
  simp [unaryEnd]

theorem unaryEnd_le (s : Bits) (p : ℕ) : unaryEnd s p ≤ s.length+1 := by
  simp only [unaryEnd]; split <;> omega

theorem unaryEnd_ge (s : Bits) (p : ℕ) (h : p ≤ s.length+1) : p ≤ unaryEnd s p := by
  simp only [unaryEnd]; split <;> omega

def headerEnd (s : Bits) (k : ℕ) : ℕ := iterate (fun _ p => unaryEnd s p) 0 k

def headerNumber (s : Bits) (k : ℕ) := unaryCount s (headerEnd s k)

def layout (s : Bits) : Layout :=
  ⟨headerNumber s 0,headerNumber s 1,headerNumber s 2,headerNumber s 3,headerNumber s 4⟩

theorem headerEnd_le (s : Bits) (k : ℕ) : headerEnd s k ≤ s.length+1 := by
  cases k with
  | zero => simp [headerEnd,iterate]
  | succ k => exact unaryEnd_le s (headerEnd s k)

theorem headerEnd_mono (s : Bits) : Monotone (headerEnd s) := by
  apply monotone_nat_of_le_succ
  intro k
  exact unaryEnd_ge s (headerEnd s k) (headerEnd_le s k)

theorem headerEnd_code (hk : Have C n) :
    Have C (fun i => headerEnd (C i).input (n i)) := by
  let v (i : ι) := headerEnd (C i).input
  exact hk.loop (Have.length.add (Have.const 1)) v (Have.const 0)
    (unaryEnd_code (current C n v)) (fun i j _ => headerEnd_le (C i).input (j+1))

theorem headerNumber_code (hk : Have C n) :
    Have C (fun i => headerNumber (C i).input (n i)) := unaryCount_code (headerEnd_code hk)

private theorem unary_at_header (s : Bits) (k : ℕ) :
    unaryField (s.drop (headerEnd s k)) 0 =
      if headerEnd s (k+1) ≤ s.length then some (headerNumber s k, s.drop (headerEnd s (k+1))) else none :=
  unary_read s (headerEnd s k)

theorem headers_at (s : Bits) : headersRead s =
    if headerEnd s 5 ≤ s.length then some (layout s,s.drop (headerEnd s 5)) else none := by
  have h0 := unary_at_header s 0
  change unaryField s 0 = _ at h0
  unfold headersRead
  rw [h0]
  by_cases h5 : headerEnd s 5 ≤ s.length
  · rw [if_pos h5]
    have he (k : ℕ) (hk : k ≤ 5) : headerEnd s k ≤ s.length :=
      (headerEnd_mono s hk).trans h5
    rw [if_pos (he 1 (by decide))]
    simp only [Bind.bind,Option.bind]
    rw [unary_at_header, if_pos (he 2 (by decide))]
    simp only [Option.bind]
    rw [unary_at_header, if_pos (he 3 (by decide))]
    simp only [Option.bind]
    rw [unary_at_header, if_pos (he 4 (by decide))]
    simp only [Option.bind]
    rw [unary_at_header, if_pos h5]
    rfl
  · rw [if_neg h5]
    by_cases h1 : headerEnd s 1 ≤ s.length
    · rw [if_pos h1]
      simp only [Bind.bind,Option.bind]
      rw [unary_at_header]
      by_cases h2 : headerEnd s 2 ≤ s.length
      · rw [if_pos h2]
        simp only [Option.bind]
        rw [unary_at_header]
        by_cases h3 : headerEnd s 3 ≤ s.length
        · rw [if_pos h3]
          simp only [Option.bind]
          rw [unary_at_header]
          by_cases h4 : headerEnd s 4 ≤ s.length
          · rw [if_pos h4]
            simp only [Option.bind]
            rw [unary_at_header,if_neg h5]
          · rw [if_neg h4]
        · rw [if_neg h3]
      · rw [if_neg h2]
    · rw [if_neg h1]; rfl

theorem sizes_of_headers (s : Bits) (h : headerEnd s 5 ≤ s.length) :
    Physical.Direct.sizes s = layout s := by
  have eq := (headersRead_exact s (layout s) (s.drop (headerEnd s 5))).mp
    ((headers_at s).trans (if_pos h))
  unfold Physical.Direct.sizes
  conv_lhs => rw [eq]
  simp [readLayout,headers,ScanDigits.readHeader,ScanDigits.header,ScanDigits.readUnary_correct,
    List.append_assoc]

end Grid.Register.RGuard
