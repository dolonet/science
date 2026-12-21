import FieldTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {e : ∀ i, Numbering (K i)}
  {a b : ∀ i, K i}

/-- Find zero as the unique additive idempotent. -/
theorem FieldTime.zero (h : FieldTime x e) : ValueTime x e (fun _ => 0) := by
  have test : TestTime x e (fun i (v : K i) => v + v = v) := by
    refine TestTime.build _ h.size ?_
    intro J B _ y s v env hv
    exact ((h.pull s env).add hv hv).eq hv
  refine test.unique h.size ?_
  intro i v
  constructor
  · intro hv
    exact add_left_cancel (hv.trans (add_zero v).symm)
  · rintro rfl
    exact add_zero 0

/-- Find one as the unique element acting trivially by left multiplication. -/
theorem FieldTime.one (h : FieldTime x e) : ValueTime x e (fun _ => 1) := by
  have test : TestTime x e (fun i (v : K i) => ∀ w : K i, v * w = w) := by
    refine TestTime.build _ h.size ?_
    intro J B _ y s v env hv
    have hJ := h.pull s env
    have acts : TestTime y (fun j => e (s j)) (fun j (w : K (s j)) => v j * w = w) := by
      refine TestTime.build _ hJ.size ?_
      intro L C _ z r w envJ hw
      exact ((hJ.pull r envJ).mul (hv.pull r envJ) hw).eq hw
    exact acts.all hJ.size
  refine test.unique h.size ?_
  intro i v
  constructor
  · intro hv
    simpa only [mul_one] using hv 1
  · rintro rfl w
    exact one_mul w

theorem FieldTime.neg (h : FieldTime x e) (ha : ValueTime x e a) :
    ValueTime x e (fun i => -a i) := by
  have test : TestTime x e (fun i v => v + a i = 0) := by
    refine TestTime.build _ h.size ?_
    intro J B _ y s v env hv
    have hJ := h.pull s env
    exact (hJ.add hv (ha.pull s env)).eq hJ.zero
  refine test.unique h.size ?_
  intro i v
  constructor
  · intro hv
    exact add_right_cancel (hv.trans (neg_add_self (a i)).symm)
  · rintro rfl
    exact neg_add_self (a i)

/-- Search for a multiplicative inverse, with zero sent to zero. -/
theorem FieldTime.inv (h : FieldTime x e) (ha : ValueTime x e a) :
    ValueTime x e (fun i => (a i)⁻¹) := by
  classical
  have test : TestTime x e (fun i v => if a i = 0 then v = 0 else a i * v = 1) := by
    refine TestTime.build _ h.size ?_
    intro J B _ y s v env hv
    have hJ := h.pull s env
    have arg := ha.pull s env
    refine ((arg.eq hJ.zero).cond (hv.eq hJ.zero)
      ((hJ.mul arg hv).eq hJ.one)).congr (fun _ => rfl) ?_
    intro j
    by_cases hz : a (s j) = 0
    · simp [hz]
    · have hfalse : truthBit (a (s j) = 0) = false :=
        Bool.eq_false_iff.mpr (fun ht => hz ((truthBit_iff _).mp ht))
      simp [hz, hfalse]
  refine test.unique h.size ?_
  intro i v
  by_cases hz : a i = 0
  · simp [hz]
  · rw [if_neg hz]
    constructor
    · intro hv
      apply mul_left_cancel₀ hz
      rw [hv, mul_inv_cancel hz]
    · rintro rfl
      exact mul_inv_cancel hz

theorem FieldTime.sub (h : FieldTime x e) (ha : ValueTime x e a) (hb : ValueTime x e b) :
    ValueTime x e (fun i => a i - b i) := by
  simpa only [sub_eq_add_neg] using h.add ha (h.neg hb)

theorem FieldTime.div (h : FieldTime x e) (ha : ValueTime x e a) (hb : ValueTime x e b) :
    ValueTime x e (fun i => a i / b i) := by
  simpa only [div_eq_mul_inv] using h.mul ha (h.inv hb)

#print axioms FieldTime.zero
#print axioms FieldTime.one
#print axioms FieldTime.neg
#print axioms FieldTime.inv
#print axioms FieldTime.sub
#print axioms FieldTime.div

end Andreev.Bit
