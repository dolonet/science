import Grid.RegisterFields

/-! Scans with an indexed test. There is one compiled body for every
length of the traversal and one scalar accumulator. -/
namespace Grid.Register
variable {ι κ : Type}
open Physical Physical.Direct Physical.Static
open Scan (Engine Family Side Fold)
variable {l : Limit} {a b : ℕ}

variable {C : Context ι} {n : ι → ℕ} {u : ι → ℕ → Bool}

def top (n : ι → ℕ) (z : Σ i, Fin (n i)) := n z.1 - (z.2.val+1)

theorem top_lt (n : ι → ℕ) (z : Σ i, Fin (n i)) : top n z < n z.1 := by
  unfold top; have := z.2.isLt; omega

theorem top_code (hn : Have C n) (v : ι → ℕ → ℕ) : Have (frame C n v) (top n) :=
  (hn.inFrame n v).sub ((counter C n v).add (Have.const 1))

theorem boolLoop (hn : Have C n) (v : ι → ℕ → Bool)
    (h0 : Test C (fun i => v i 0))
    (hstep : ∀ (D : Context (Σ i, Fin (n i))),
      (∀ z, (D z).input = (C z.1).input) →
      (∀ f, Have C f → Have D (fun z => f z.1)) →
      Have D (fun z => z.2.val) →
      Test D (fun z => v z.1 z.2.val) →
      Test D (fun z => v z.1 (z.2.val+1))) :
    Test C (fun i => v i (n i)) := by
  let a i j := (v i j).toNat
  exact hn.loop (Have.const 1) a h0.nat
    (hstep (frame C n a) (fun _ => rfl) (fun _ h => h.inFrame n a)
      (counter C n a) (current C n a)).nat (fun _ _ _ => Bool.toNat_le _)

theorem tally_le (p : ℕ → Bool) (n : ℕ) : Scan.tally p 0 n ≤ n := by
  rw [Scan.tally_spec,zero_add]
  exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)

theorem tally_succ (p : ℕ → Bool) (n : ℕ) :
    Scan.tally p 0 (n+1) = Scan.tally p 0 n + (p n).toNat := by
  rw [Scan.tally,Scan.tally_spec,Scan.tally_spec]
  cases p n <;> simp [Nat.add_comm]

theorem tally_code (hn : Have C n)
    (h : Test (indexed C n) (fun z => u z.1 z.2.val)) :
    Have C (fun i => Scan.tally (u i) 0 (n i)) := by
  let v i := Scan.tally (u i) 0
  refine hn.loop hn v (Have.const 0) ?_
    (fun i j hj => (tally_le (u i) (j+1)).trans hj)
  have hc := (current C n v).add ((h.push (fun z => v z.1 z.2.val)).nat)
  exact hc.congr (fun z => (tally_succ _ _).symm)

theorem all_code (hn : Have C n) {p : ∀ i, Fin (n i) → Bool}
    (h : Test (indexed C n) (fun z => p z.1 z.2)) :
    Test C (fun i => decide (∀ j, p i j = true)) := by
  let v i j := decide (∀ k : Fin (n i), k.val < j → p i k = true)
  let a i j := (v i j).toNat
  have hh : Test C (fun i => v i (n i)) := by
    refine hn.loop (Have.const 1) a ?_ ?_ (fun _ _ _ => Bool.toNat_le _)
    · apply (Have.const 1).congr; simp [a,v]
    have hp : Test (frame C n a) (fun z => v z.1 z.2.val) := current C n a
    refine (hp.and (h.push (fun z => a z.1 z.2.val))).nat.congr ?_
    intro z; dsimp only [a]; apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    simp only [v,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨hl,he⟩ k hk
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
      · exact hl k hlt
      · exact (Fin.ext heq : k = z.2).symm ▸ he
    · exact fun h => ⟨fun k hk => h k (by omega),h z.2 (by omega)⟩
  apply hh.congr
  intro i
  simp [v,Fin.isLt]

end Grid.Register
