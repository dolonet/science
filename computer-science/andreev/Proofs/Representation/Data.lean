import GridRows
namespace DG285.Plane
open Grid Andreev
open scoped Classical
noncomputable section

variable {F K : Type} [Field F] [Fintype F] [Field K] {s n : ℕ}
    (t : Tower F K) (z : Scheme F s) (c : Grid.Circuit n s)

def symbol (x : Bool) := t.pair (z.bit x) (z.enc ⟨false,false,x⟩)

/-- Even when an input is also the output, the extra test is off the diagonal. -/
theorem symbol_allowed (a : Fin n) (x : Bool) :
    symbol t z x ∈ lists t z c (address t z c a) := by
  let i := c.input a
  refine ⟨z.A i,z.B i,z.bit x,z.enc ⟨false,false,x⟩,rfl,rfl,?_,?_,?_⟩
  · intro j _
    exact ⟨x,rfl⟩
  · intro j hj
    have e : i = j := z.B.injective hj
    subst j
    refine ⟨⟨false,false,x⟩,?_,rfl⟩
    rw [show c.node i = .input a from c.input_node a]
    exact ⟨rfl,rfl⟩
  · intro j k hj hk b r hb hr
    have e1 : i = j := z.A.injective hj
    have e2 : i = k := z.B.injective hk
    have e3 := z.bit.injective hb
    have e4 := z.enc.injective hr
    subst j; subst k; subst b; subst r
    rw [show c.node i = .input a from c.input_node a]
    exact ⟨fun _ => ⟨⟨rfl,rfl⟩,rfl⟩,trivial,
      fun ho hc => (c.outputColumn_ne (hc.symm.trans ho)).elim⟩

theorem data_exact (a : Fin n) (y : K) :
    y ∈ lists t z c (address t z c a) ↔ ∃ x, y = symbol t z x := by
  constructor
  · rintro ⟨u,v,b,r,he,hy,hr,hc,ht⟩
    have h : (z.A (c.input a),z.B (c.input a)) = (u,v) := t.pt_inj he
    cases h
    obtain ⟨x,rfl⟩ := hr (c.input a) rfl
    obtain ⟨⟨l,r,v⟩,_,rfl⟩ := hc (c.input a) rfl
    obtain ⟨hleg, hout⟩ :=
      (ht (c.input a) (c.input a) rfl rfl x ⟨l,r,v⟩ rfl rfl).1 rfl
    rw [c.input_node] at hleg
    change l = false ∧ r = false at hleg
    change x = v at hout
    obtain ⟨rfl,rfl⟩ := hleg
    subst v
    exact ⟨x,hy⟩
  · rintro ⟨x,rfl⟩
    exact symbol_allowed t z c a x

def Symbols {k : ℕ} (rep : Projection.Representation K K
    (Projection.BoundedPolynomial K k) (Fin n) Bool) : Prop :=
  ∀ i, ∃ sym : Bool ↪ K,
    (∀ y, rep.marked (rep.address i) y ↔ ∃ x, y = sym x) ∧
    ∀ x, rep.read i (sym x) = x

open Bridge
theorem padded_symbols [DecidableEq K] (hs : 0 < s) (big : 8*(s-1) < Fintype.card F)
    (Z : Finset K) (disj : Disjoint (rows t) Z) :
    Symbols (assemble (raw t z c hs big) Z disj (solutions c) (solutions_read c)) := by
  intro i
  let A := raw t z c hs big
  let r := scale A Z i
  have hr : r ≠ 0 := scale_ne_zero A Z disj i
  let sym := fun x => r * symbol t z x
  have rd (x) : unscale A Z i (sym x) = x := by
    change readBit t z (r * symbol t z x / r) = x
    rw [mul_div_cancel_left₀ _ hr]
    exact readBit_correct t z _ _
  have inj : Function.Injective sym := fun x y h =>
    (rd x).symm.trans ((congrArg (unscale A Z i) h).trans (rd y))
  refine ⟨⟨sym,inj⟩, ?_, rd⟩
  intro y
  change y ∈ paddedRow (rows t) Z (lists t z c) (address t z c i) ↔ ∃ x, y = sym x
  have hi : address t z c i ∈ rows t := pt_mem t _ _
  rw [paddedRow, if_pos hi, Set.mem_image]
  constructor
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨x,rfl⟩ := (data_exact t z c i w).mp hw
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,symbol_allowed t z c i x,rfl⟩

#print axioms data_exact
#print axioms padded_symbols
end
end DG285.Plane
