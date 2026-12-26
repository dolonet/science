import Grid.VerifierFormula

/-!
# Section 7.3, Proposition 17. Checking a dictionary witness

The fixed-screen, fixed-length Boolean formula has arbitrary data bits
for the whole truth table, binary budget and witness. Formula size counts
each constant and each input read as well as binary gates, with no sharing.
This proves polynomial verifier size in that model. Uniform generation of
the geometric layout on a machine from a list of side lengths is separate.
-/
namespace Grid.Verifier
open Finset Gate

/-- Here n counts cells, N counts images, r counts records, and k counts
the bits of the budget. The term with coefficient N pays for all entries. -/
def operations (n N r k : ℕ) :=
  5 + 4*k + 2*k^2 + r*(10+8*n+16*n^2+12*n^3+4*n^4) +
    N*(4+r*(2+4*n^2+8*n^3))

variable {G : Type} [AddCommGroup G] [DecidableEq G] {X : Finset G} {r k l : ℕ}

theorem body_count (X : Finset G) (full : Bool) (r k : ℕ) :
    (body X full r k).cost = operations X.card (2^X.card) r k := by
  rw [cost_eq]
  simp only [Address,Pair,Fintype.card_fin,Fintype.card_prod,Fintype.card_coe,
    card_powerset,le_count,foldSize,operations]
  ring

theorem formula_count (X : Finset G) (full : Bool) (l k : ℕ) :
    (formula X full l k).2.cost =
      if wellSized X.card l then
        operations X.card (2^X.card) (l/width X.card) k else 1 := by
  rw [formula]
  by_cases h : wellSized X.card l
  · rw [dif_pos h,if_pos h,cost_eq,← body_count X full,cost_eq]
  · rw [dif_neg h,if_neg h]; rfl

theorem operations_mono {n N r k m : ℕ} (hn : n ≤ m) (hN : N ≤ m) (hr : r ≤ m) (hk : k ≤ m) :
    operations n N r k ≤ operations m m m m := by
  have hh (a d : ℕ) : a*n^d ≤ a*m^d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
  have hl (a : ℕ) : a*n ≤ a*m := Nat.mul_le_mul_left _ hn
  have h1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (le_refl 10) (hl 8)) (hh 16 2)) (hh 12 3)) (hh 4 4)
  have h2 := Nat.add_le_add (Nat.add_le_add (le_refl 2) (hh 4 2)) (hh 8 3)
  have hb := Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hk) 5)
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hk 2))
  exact Nat.add_le_add (Nat.add_le_add hb (Nat.mul_le_mul hr h1))
    (Nat.mul_le_mul hN (Nat.add_le_add_left (Nat.mul_le_mul hr h2) 4))

def polynomial (m : ℕ) := 5 + 18*m + 12*m^2 + 16*m^3 + 16*m^4 + 12*m^5

theorem operation_polynomial (m : ℕ) : operations m m m m = polynomial m := by
  unfold operations polynomial
  ring

/-- The bound includes malformed witnesses of any length. -/
theorem verifier_size (X : Finset G) (full : Bool) (l k : ℕ) :
    (formula X full l k).2.cost ≤ polynomial (2^X.card + k) := by
  rw [formula_count,← operation_polynomial]
  split
  · rename_i h
    have hn := Recognition.n_le_two_pow X.card
    exact operations_mono (by omega) (by omega)
      (h.2.trans (Nat.le_add_right ..)) (by omega)
  · unfold operations
    exact (show 1 ≤ 5 from by decide).trans ((Nat.le_add_right ..).trans
      ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))

theorem witness_size (X : Finset G) (k : ℕ) :
    2^X.card * width X.card ≤
      2*(2^X.card+k)^2 + (2^X.card+k)^3 := by
  let m := 2^X.card+k
  have hn := Recognition.n_le_two_pow X.card
  have hm : X.card ≤ m := by dsimp only [m]; omega
  calc
    _ ≤ m * width m := Nat.mul_le_mul (Nat.le_add_right ..)
      (Nat.add_le_add (Nat.mul_le_mul_left _ hm) (Nat.pow_le_pow_left hm _))
    _ = 2*m^2+m^3 := by unfold width; ring

/-- Both shift conventions and all nonempty finite screens with an anchor. -/
theorem proposition17_verifier (o : Anchor G) (hx : X.Nonempty) (full : Bool)
    (b : Fin k → Bool) (f : Address X → Bool) :
    let m := 2^X.card + k
    (Certificate.Dictionary X full
        ((univ.filter (fun E : Address X => f E = true)).image Subtype.val)
        (Complexity.Projection.value b) ↔
      ∃ l ≤ 2*m^2+m^3, ∃ w : Fin l → Bool, verify X full b w f = true) ∧
    ∀ l, (formula X full l k).2.cost ≤ polynomial m := by
  refine ⟨⟨?_,?_⟩,fun l => verifier_size X full l k⟩
  · intro h
    obtain ⟨l,hl,w,hw⟩ := complete o hx full b f h
    exact ⟨l,hl.trans (witness_size X k),w,hw⟩
  · rintro ⟨_,_,w,h⟩
    exact sound full b w f h

end Grid.Verifier
