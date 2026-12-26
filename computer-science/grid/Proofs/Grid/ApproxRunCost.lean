import Grid.ApproxRunTransfer
import Grid.ApproxRunPrecompute
import Mathlib.Tactic.GCongr

/-! A polynomial budget in the original truth-table length. The
opaque optimizer contributes its actual declared execution charge.
An output-length bound rules out an uncharged arbitrarily large
reply. -/
namespace Grid.ApproxRun
open Complexity

def Polynomial (run : Runner) : Prop :=
  (∃ c d : ℕ, ∀ bits, (run bits).2 ≤ c*(bits.length+1)^d) ∧
  ∀ bits out, (run bits).1 = some out → out.length ≤ (run bits).2

private theorem extractCharge_mono {m M s S : ℕ} (hm : m ≤ M) (hs : s ≤ S) :
    extractCharge m s ≤ extractCharge M S := by
  unfold extractCharge frameCharge frameSize termOutputBound
  gcongr

private theorem arity_le_input (T : Truth) : T.arity ≤ T.bits.length :=
  ((Nat.le_succ _).trans (Estimates.twoPow _)).trans_eq T.full.symm

def suppliedBudget (c d L : ℕ) := c*(4*L+1)^d

def transferCharge (C : Catalogue) (c d L : ℕ) :=
  inputCharge L+lookupCharge C L+guardCharge L+suppliedBudget c d L+
    extractCharge L (suppliedBudget c d L)+1

theorem transfer_cost {solve : Runner} {c d : ℕ}
    (hc : ∀ bits, (solve bits).2 ≤ c*(bits.length+1)^d)
    (hl : ∀ bits out, (solve bits).1 = some out → out.length ≤ (solve bits).2)
    (cap : ℕ) (C : Catalogue) (bits : List Bool) :
    (transfer cap C solve bits).2 ≤ transferCharge C c d bits.length := by
  unfold transfer
  split
  · exact Nat.le_add_right .. |>.trans
      ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans
        ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))
  · rename_i T hT
    have he := (readTruth_exact bits T).mp hT
    subst bits
    unfold runTruth
    split
    · have h := lookup_cost T.bits C
      unfold transferCharge
      exact (Nat.add_le_add_left h _).trans ((Nat.le_add_right ..).trans
        ((Nat.le_add_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))))
    · let g := guardMeter T
      let z := solve g.1.bits
      have hg : g.2 ≤ guardCharge T.bits.length := guard_cost T
      have hz : z.2 ≤ suppliedBudget c d T.bits.length := by
        have h := hc g.1.bits
        have hh : g.1.bits.length = 4*T.bits.length := guard_count T
        rw [hh] at h
        exact h
      change inputCharge T.bits.length+(match z.1 with
        | none => (none,g.2+z.2+1)
        | some a => ((extractMeter T.arity a).1,g.2+z.2+(extractMeter T.arity a).2+1)).2 ≤ _
      split
      · unfold transferCharge
        omega
      · rename_i raw hr
        have ha : raw.length ≤ suppliedBudget c d T.bits.length := (hl g.1.bits raw hr).trans hz
        have hb := (extractMeter_cost T.arity raw).trans (extractCharge_mono (arity_le_input T) ha)
        unfold transferCharge
        dsimp only
        omega

private theorem lookup_paid (bits : List Bool) (C : Catalogue) (out : List Bool)
    (h : (lookup bits C).1 = some out) : out.length ≤ (lookup bits C).2 := by
  induction C with
  | nil => contradiction
  | cons a C ih =>
    obtain ⟨k,v⟩ := a
    unfold lookup at h ⊢
    dsimp only at h ⊢
    by_cases hc : (sameBits bits k).1 = true
    · rw [if_pos hc] at h ⊢
      have he := Option.some.inj h
      rw [← he]
      omega
    · rw [if_neg hc] at h ⊢
      have hh := ih h
      omega

private theorem extract_paid (m : ℕ) (raw out : List Bool)
    (h : (extractMeter m raw).1 = some out) : out.length ≤ (extractMeter m raw).2 := by
  unfold extractMeter at h ⊢
  dsimp only at h ⊢
  by_cases hmod : raw.length % frameSize (m+2) = 0
  · rw [if_pos hmod] at h ⊢
    have he := Option.some.inj h
    rw [← he,List.length_append]
    omega
  · simp [hmod] at h

theorem transfer_paid (cap : ℕ) (C : Catalogue) (solve : Runner) (bits out : List Bool)
    (h : (transfer cap C solve bits).1 = some out) :
    out.length ≤ (transfer cap C solve bits).2 := by
  cases hT : readTruth bits with
  | none => simp [transfer,hT] at h
  | some T =>
    simp only [transfer,hT] at h ⊢
    apply Nat.le_trans _ (Nat.le_add_left ..)
    by_cases hm : T.arity < cap
    · simp only [runTruth,if_pos hm] at h ⊢
      exact lookup_paid _ _ _ h
    · simp only [runTruth,if_neg hm] at h ⊢
      cases ha : (solve (guardMeter T).1.bits).1 with
      | none => simp [ha] at h
      | some raw =>
        simp only [ha] at h ⊢
        have hh := extract_paid _ _ out h
        omega

private def PolyBound (f : ℕ → ℕ) : Prop := ∃ c d, ∀ L, f L ≤ c*(L+1)^d

private theorem polyConst (k : ℕ) : PolyBound (fun _ => k) :=
  ⟨k,0,fun _ => by simp⟩

private theorem polyInput : PolyBound id :=
  ⟨1,1,fun L => by simp⟩

private theorem polyAdd {a b : ℕ → ℕ} (ha : PolyBound a) (hb : PolyBound b) :
    PolyBound (fun L => a L+b L) := by
  obtain ⟨k,d,hk⟩ := ha
  obtain ⟨l,e,hl⟩ := hb
  refine ⟨k+l,max d e,fun L => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((hk L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..))))
    ((hl L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..))))

private theorem polyMul {a b : ℕ → ℕ} (ha : PolyBound a) (hb : PolyBound b) :
    PolyBound (fun L => a L*b L) := by
  obtain ⟨k,d,hk⟩ := ha
  obtain ⟨l,e,hl⟩ := hb
  refine ⟨k*l,d+e,fun L => ?_⟩
  rw [Nat.pow_add]
  exact (Nat.mul_le_mul (hk L) (hl L)).trans_eq (by ac_rfl)

private theorem polyPow {a : ℕ → ℕ} (h : PolyBound a) (d : ℕ) :
    PolyBound (fun L => (a L)^d) := by
  induction d with
  | zero => exact polyConst 1
  | succ d ih =>
    simpa only [pow_succ] using polyMul ih h

private theorem polyFrame {f : ℕ → ℕ} (h : PolyBound f) :
    PolyBound (fun L => frameSize (f L+2)) :=
  polyMul (polyConst 3) (polyAdd h (polyConst 2))

private theorem polyTerm {f : ℕ → ℕ} (h : PolyBound f) :
    PolyBound (fun L => termOutputBound (f L)) :=
  polyAdd (polyMul h (polyAdd h (polyConst 3))) (polyConst 1)

private theorem polyRecord {f : ℕ → ℕ} (h : PolyBound f) :
    PolyBound (fun L => frameCharge (f L)) := by
  unfold frameCharge
  exact polyAdd (polyAdd (polyAdd (polyAdd (polyAdd
    (polyMul (polyAdd (polyMul (polyConst 2) (polyFrame h)) (polyConst 5)) h)
    (polyConst 1)) h) (polyConst 1)) (polyMul (polyConst 16) (polyPow (polyAdd h (polyConst 3)) 3)))
    (polyTerm h)

private theorem polyExtract {f b : ℕ → ℕ} (hf : PolyBound f) (hb : PolyBound b) :
    PolyBound (fun L => extractCharge (f L) (b L)) := by
  unfold extractCharge
  have ha := polyMul (polyAdd (polyAdd (polyAdd (polyRecord hf) hb) (polyFrame hf)) (polyConst 5)) hb
  have hc := polyMul hb (polyTerm hf)
  have hd := polyMul (polyConst 4) hf
  have he := polyMul (polyConst 8) (polyPow (polyAdd (polyAdd hb hf) (polyConst 1)) 2)
  exact polyAdd (polyAdd (polyAdd (polyAdd (polyAdd (polyAdd ha (polyConst 1)) hc) hd)
    (polyConst 6)) hb) he

theorem transferCharge_polynomial (C : Catalogue) (c d : ℕ) :
    ∃ k e : ℕ, ∀ L, transferCharge C c d L ≤ k*(L+1)^e := by
  change PolyBound (transferCharge C c d)
  have hI := polyInput
  have hb : PolyBound (suppliedBudget c d) :=
    polyMul (polyConst c) (polyPow (polyAdd (polyMul (polyConst 4) hI) (polyConst 1)) d)
  have hr : PolyBound inputCharge :=
    polyMul (polyConst 8) (polyPow (polyAdd hI (polyConst 1)) 2)
  have hl : PolyBound (lookupCharge C) :=
    polyAdd (polyAdd (polyMul (polyConst C.length) (polyAdd hI (polyConst 3)))
      (polyConst (tableVolume C))) (polyConst 1)
  have hg : PolyBound guardCharge :=
    polyAdd (polyMul (polyAdd hI (polyConst 9)) (polyMul (polyConst 4) hI)) (polyConst 1)
  exact polyAdd (polyAdd (polyAdd (polyAdd (polyAdd hr hl) hg) hb) (polyExtract hI hb)) (polyConst 1)

theorem transfer_polynomial {solve : Runner} (h : Polynomial solve) (cap : ℕ)
    (C : Catalogue) : Polynomial (transfer cap C solve) := by
  obtain ⟨c,d,hc⟩ := h.1
  obtain ⟨K,E,he⟩ := transferCharge_polynomial C c d
  exact ⟨⟨K,E,fun bits => (transfer_cost hc h.2 cap C bits).trans (he bits.length)⟩,
    transfer_paid cap C solve⟩

/-- Finite setup chooses a fixed catalogue. The solver produced by
the reduction is the computable `transfer` with that catalogue and
the input template solver as parameters. -/
theorem approximation_transfer {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (full : Bool) (solve : Runner) (hp : Polynomial solve) (hs : TemplateApprox full ε solve) :
    ∃ ans, Polynomial ans ∧ DnfApprox (ε/2) ans := by
  let cap := Row.approximationThreshold ε
  let C := computedCatalogue cap
  exact ⟨transfer cap C solve,transfer_polynomial hp cap C,
    transfer_approx hε hε' le_rfl C (computedCatalogue_exact cap) full solve hs⟩


end Grid.ApproxRun
