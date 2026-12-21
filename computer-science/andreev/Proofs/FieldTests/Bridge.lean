import Andreev.Padding
import Andreev.Joint

/-! Gluing the row construction to the weighted projection.
The ONLY input about the algebraic encoding is restricted to the old cap and
the retained addresses. No bijection on padded polynomials is assumed. -/

namespace DG285.Bridge
open Andreev Andreev.Projection Polynomial
open scoped BigOperators Classical
noncomputable section

variable {K I W : Type*} [Field K] {d : ℕ}

/-- W is the set of locally consistent witnesses, before decoding.
The hard algebraic step is explicitly isolated in 'decode' and 'label'. -/
structure Raw (K I W : Type*) [Field K] (d : ℕ) (bits : W → I → Bool) where
  rows : Finset K
  lists : K → Set K
  address : I ↪ K
  retained : ∀ i, address i ∈ rows
  read : I → K → Bool
  decode : {p : K[X] // Old rows lists d p} ≃ W
  label : ∀ p i, read i (p.val.eval (address i)) = bits (decode p) i

variable [DecidableEq K] {bits : W → I → Bool} (A : Raw K I W d bits)
    (Z : Finset K)

def table : Table K K (BoundedPolynomial K (Z.card + d)) where
  value p x := p.val.eval x
  marked x y := y ∈ paddedRow A.rows Z A.lists x

/-- Unpack the cap subtype and the row predicate without changing p. -/
def flatten :
    {p // (table A Z).Contains p} ≃
      {p : K[X] // Padded A.rows Z A.lists (Z.card + d) p} where
  toFun p := ⟨p.val.val, p.val.property, p.property⟩
  invFun p := ⟨⟨p.val, p.property.1⟩, p.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def scale (i : I) := (rootProduct Z).eval (A.address i)

theorem scale_ne_zero (hUZ : Disjoint A.rows Z) (i : I) : scale A Z i ≠ 0 :=
  fun h => Finset.disjoint_left.mp hUZ (A.retained i)
    ((eval_rootProduct_eq_zero_iff Z _).mp h)

/-- Divide by the nonzero multiplier at the retained address. -/
def unscale (i : I) (y : K) := A.read i (y / scale A Z i)

def toOld (h : Disjoint A.rows Z) :
    {p // (table A Z).Contains p} ≃ {p : K[X] // Old A.rows A.lists d p} :=
  (flatten A Z).trans (paddingEquiv A.rows Z h A.lists d).symm

theorem local_read (h : Disjoint A.rows Z) (p : {p // (table A Z).Contains p}) (i : I) :
    unscale A Z i ((table A Z).value p.val (A.address i)) =
      bits (A.decode (toOld A Z h p)) i := by
  let e := paddingEquiv A.rows Z h A.lists d
  have hp : rootProduct Z * (toOld A Z h p).val = p.val.val :=
    congrArg Subtype.val (e.apply_symm_apply (flatten A Z p))
  change A.read i (p.val.val.eval (A.address i) / scale A Z i) = _
  rw [← hp, eval_mul]
  change A.read i (scale A Z i * _ / scale A Z i) = _
  rw [mul_div_cancel_left₀ _ (scale_ne_zero A Z h i)]
  exact A.label _ _

variable {accept : (I → Bool) → Prop}

/-- Logic and algebra meet only at W and its local bit readout. -/
def assemble (h : Disjoint A.rows Z)
    (logic : W ≃ {x // accept x}) (reads : ∀ w, (logic w).val = bits w) :
    Representation K K (BoundedPolynomial K (Z.card + d)) I Bool where
  toTable := table A Z
  address := A.address
  read := unscale A Z
  accepts := accept
  equiv := ((toOld A Z h).trans A.decode).trans logic
  read_eq p i := by
    change unscale A Z i _ = (logic (A.decode (toOld A Z h p))).val i
    rw [reads]
    exact local_read A Z h p i

/-- Sufficient free rows give a table at the requested cap k. -/
theorem at_cap [Fintype K] {k : ℕ} (hk : d ≤ k)
    (room : k-d ≤ Fintype.card K - A.rows.card)
    (logic : W ≃ {x // accept x}) (reads : ∀ w, (logic w).val = bits w) :
    ∃ r : Representation K K (BoundedPolynomial K k) I Bool,
      r.accepts = accept ∧ r.address = A.address ∧
      ∀ p x, r.value p x = p.val.eval x := by
  obtain ⟨B,hB,hc,_⟩ := exists_padding A.rows A.lists hk room
  have e : B.card + d = k := by rw [hc, Nat.sub_add_cancel hk]
  subst k
  exact ⟨assemble A B hB logic reads, rfl, rfl, fun _ _ => rfl⟩

#print axioms local_read
#print axioms assemble
#print axioms at_cap

end
end DG285.Bridge
