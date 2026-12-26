import Grid.Failure
import Mathlib.Data.Fintype.Prod

/-! Section 3. Encode both shifts by the coordinates of the images of one
fixed black cell. A shift may have negative coordinates. The two addressed
cells are always on the screen. -/
namespace Grid.CertificateBits
open Finset

def bits : (k : ℕ) → ℕ → (Fin k → Bool)
  | 0, _, _ => false
  | k+1, x, i => Fin.cases (decide (x%2 = 1)) (bits k (x/2)) i

theorem injective : ∀ {k x y : ℕ}, x < 2^k → y < 2^k → bits k x = bits k y → x = y := by
  intro k
  induction k with
  | zero =>
    intro x y hx hy _
    rw [pow_zero] at hx hy; omega
  | succ k ih =>
    intro x y hx hy he
    rw [pow_succ] at hx hy
    have h0 := congrFun he 0
    simp [bits] at h0
    have hs : bits k (x/2) = bits k (y/2) := by
      funext i
      simpa [bits] using congrFun he i.succ
    have := ih (by omega) (by omega) hs
    omega

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n a : ι → ℤ}
variable {A B T : Finset (ι → ℤ)}

abbrev width (n : ι → ℤ) (i : ι) := (n i).toNat.log2+1
abbrev Address (n : ι → ℤ) := (i : ι) → Fin (width n i) → Bool
def encode (n a v : ι → ℤ) : Address n :=
  fun i => bits (width n i) ((a+v) i).toNat

theorem address_size (n : ι → ℤ) :
    Fintype.card (Address n × Address n) = 2^(2*∑ i, width n i) := by
  rw [Fintype.card_prod,two_mul,pow_add]
  have e : Fintype.card (Address n) = 2^∑ i, width n i := by
    unfold Address
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact prod_pow_eq_pow_sum _ _ _
  rw [e]

theorem address_inj (ha : a ∈ A) {v u : ι → ℤ}
    (hv : v ∈ fits (screen n) A) (hu : u ∈ fits (screen n) A)
    (he : encode n a v = encode n a u) : v = u := by
  have H (w : ι → ℤ) (hw : w ∈ fits (screen n) A) (i : ι) :
      1 ≤ (a+w) i ∧ ((a+w) i).toNat < 2^width n i := by
    have h := mem_screen.mp ((fits_iff ⟨a,ha⟩).mp hw (shifted ha w)) i
    exact ⟨h.1,(Int.toNat_le_toNat h.2).trans_lt Nat.lt_log2_self⟩
  apply add_left_cancel (a:=a)
  funext i
  have h := H v hv i
  have g := H u hu i
  have := injective h.2 g.2 (congrFun he i)
  have heq := congrArg Int.ofNat this
  simpa only [Int.ofNat_eq_coe, Int.toNat_of_nonneg (show 0 ≤ (a+v) i by omega), Int.toNat_of_nonneg (show 0 ≤ (a+u) i by omega)] using heq

theorem certificate (h : Valid (screen n) A B T) (ha : a ∈ A)
    (hf : ¬Dictionary (screen n) (table (screen n) A B T)) :
    ∃ c : Address n × Address n, ∃ v ∈ T, ∃ u ∈ fits (screen n) A \ T,
      shift A v ∈ table (screen n) A B T ∧ shift A u ∉ table (screen n) A B T ∧
      ∀ p ∈ fits (screen n) A, ∀ q ∈ fits (screen n) A,
        (encode n a p,encode n a q) = c ↔ p = v ∧ q = u := by
  rcases failure_certificate (axes ι) h hf with ⟨he,_⟩|⟨_,v,hv,u,hu,yes,no⟩
  · simp [he] at ha
  refine ⟨(encode n a v,encode n a u),v,hv,u,hu,yes,no,fun p hp q hq => ?_⟩
  rw [Prod.mk.injEq]
  exact ⟨fun e => ⟨address_inj ha hp (h.fitsBlack ⟨a,ha⟩ (h.allowed hv)) e.1,
     address_inj ha hq (mem_sdiff.mp hu).1 e.2⟩,by rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩⟩

end Grid.CertificateBits
