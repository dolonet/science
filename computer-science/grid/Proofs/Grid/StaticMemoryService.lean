import Grid.StaticMemoryReader

/-! Simultaneous service scratch and stored assignment blocks.
A discriminator selects the mode actually being executed. All
counterexample and Horn buffers come from their prefix constructors. -/
namespace Grid.Physical.Static.Memory
open Scan Direct Run Charge Succinct SuccinctCost SignedHorn
open Dispatch (bitsPerWord)
open Grid.Physical.Live (probeWidth bound_fits)
open ScanDigits (encode decode)

variable {d B m t : ℕ}

def ServicePrefix {m : ℕ} (get : Direct.Job m → Bool) (b : Engine) (r i : ℕ) : Prop :=
  match b with
  | .plain => True
  | .path => r ≤ 2*(callLimit get).val+3 ∧ i ≤ callDigits m
  | .horn _ => r ≤ (callLimit get).val/2 ∧ i ≤ m
  | .counterexample => i ≤ m

def serviceScalar {m : ℕ} (M K e : ℕ) (get : Direct.Job m → Bool) (b : Engine)
    (w : List Bool) (r i : ℕ) : List Bool :=
  let W := probeWidth K e M
  match b with
  | .plain => []
  | .path =>
    let source := digitPrefix m (pathPrefix get w r).value.2
    pathBits K e M get w r ++ encode (bitsPerWord M) (decode (source.take i))
  | .horn _ => Grid.Scan.bitsOf W (hornWords get r i)
  | .counterexample => Grid.Scan.bitsOf W [m,i,(imagePrefix m w i).length,w.length]

def serviceScalarCap (M K e : ℕ) := 12*probeWidth K e M+2*bitsPerWord M

theorem witness_decode_fit (m M : ℕ) (hm : m ≤ M) (s : List Bool) (i : ℕ) :
    decode ((digitPrefix m s).take i) < 2 ^ bitsPerWord M := by
  have h := (Grid.RectReader.word_roundtrip ((digitPrefix m s).take i)).2
  rw [List.length_take] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide)
    ((min_le_right ..).trans ((digitPrefix_length ..).trans (witnessDigit_fit m M hm))))

theorem serviceScalar_bound {m : ℕ} (M g K e : ℕ) (get : Direct.Job m → Bool) (b : Engine)
    (w : List Bool) (r i : ℕ) (hm : m ≤ M) (hp : ServicePrefix get b r i)
    (hw : w.length ≤ Wire.certificateLimit M g) (H : Wire.certificateLimit M g ≤ K*(M+1)^e) :
    (serviceScalar M K e get b w r i).length ≤ serviceScalarCap M K e := by
  let W := probeWidth K e M
  cases b with
  | plain => exact Nat.zero_le _
  | path =>
    have hb := (pathBits_spec get w r M g K e hm hp.1 hw H).1
    simp only [serviceScalar,List.length_append,ScanDigits.encode_length,serviceScalarCap]
    exact (Nat.add_le_add_right hb _).trans_eq (by ring)
  | horn k =>
    have hb := (hornWords_pack get r i g K e hm hp.1 hp.2 H).1
    change (Grid.Scan.bitsOf W (hornWords get r i)).length ≤ _
    rw [hb]
    change 6*W ≤ 12*W+2*bitsPerWord M
    omega
  | counterexample =>
    change (Grid.Scan.bitsOf W [m,i,(imagePrefix m w i).length,w.length]).length ≤ _
    have he : (Grid.Scan.bitsOf W [m,i,(imagePrefix m w i).length,w.length]).length = 4*W := by
      unfold Grid.Scan.bitsOf
      rw [ScanDigits.join_length_uniform _ W,List.length_map]
      · rfl
      · intro l hl
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
        exact ScanDigits.encode_length _ _
    rw [he]
    change 4*W ≤ 12*W+2*bitsPerWord M
    omega

theorem image_words_fit {m M g K e : ℕ} (w : List Bool) (i : ℕ) (hm : m ≤ M) (hi : i ≤ m)
    (hw : w.length ≤ Wire.certificateLimit M g) (H : Wire.certificateLimit M g ≤ K*(M+1)^e) :
    let ws := [m,i,(imagePrefix m w i).length,w.length]
    Grid.Scan.readWords (probeWidth K e M) (Grid.Scan.bitsOf (probeWidth K e M) ws) 4 = ws := by
  have hc := certificate_grows M g
  have hi' := imagePrefix_capacity m M w i hm
  apply Grid.Scan.roundtrip
  intro x hx
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  apply bound_fits K e M x
  apply LE.le.trans _ H
  rcases hx with rfl|rfl|rfl|rfl <;> omega

theorem serviceScalar_log (K e : ℕ) :
    ∀ M, serviceScalarCap M K e ≤ (12*(K.size+e+1)+6)*(M+2).size := by
  intro M
  have h : 1 ≤ (M+2).size := Nat.size_pos.mpr (by omega)
  have he := Nat.le_mul_of_pos_right (K.size+1) h
  have hw : probeWidth K e M ≤ (K.size+e+1)*(M+2).size := by
    unfold probeWidth
    rw [show K.size+e+1=K.size+1+e by omega,add_mul (K.size+1) e]
    omega
  unfold serviceScalarCap
  rw [add_mul,mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left 12 hw)
    ((Nat.mul_le_mul_left 2 (bitsPerWord_log M M le_rfl)).trans_eq (by ring))

end Grid.Physical.Static.Memory
