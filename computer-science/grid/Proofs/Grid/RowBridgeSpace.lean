import Grid.RowBridgeMain

/-! Local state of the two replay passes. The width and reference
registers only hold prefixes of their current field. Validation
keeps at most three literals live. The source and sink are external. -/
namespace Grid.RowBridge
open Grid.ScanDigits Grid.Complexity.Stream

def phaseFits (w : ℕ) : Phase → Prop
  | .tag | .sign => True
  | .digits _ left v => left < w ∧ v < 2 ^ (w-(left+1))

def bodyFits {σ : Type} (n w : ℕ) : Body σ → Prop
  | .bad => True
  | .done phase t _ => phaseFits w phase ∧ t.length ≤ 3 ∧ ∀ a ∈ t, a.2 < n

theorem shiftBit_fits {v k : ℕ} (h : v < 2 ^ k) (b : Bool) : shiftBit v b < 2 ^ (k+1) := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  unfold shiftBit
  rw [pow_succ]
  omega

theorem pushAddress_fits {σ : Type} (n w : ℕ) (p : Bool) (v : ℕ) (t : RawTerm) (s : σ)
    (ht : ∀ a ∈ t, a.2 < n) :
    bodyFits n w (pushAddress n p v t s) := by
  unfold pushAddress
  split
  · rename_i h
    exact ⟨trivial,by simp; omega,fun a ha =>
      (List.mem_cons.mp ha).elim (fun ha => ha ▸ h.1) (ht a)⟩
  · trivial

theorem bodyBit_fits {σ : Type} (use : Consume σ) (n w : ℕ) (s : Body σ) (b : Bool)
    (h : bodyFits n w s) : bodyFits n w (bodyBit use n w s b) := by
  cases s with
  | bad => trivial
  | done ph t out =>
    obtain ⟨hp,ht,hr⟩ := h
    cases ph with
    | tag =>
      cases b
      · exact ⟨trivial,by simp,by simp⟩
      · exact ⟨trivial,ht,hr⟩
    | sign =>
      cases w with
      | zero => exact pushAddress_fits _ _ _ _ _ _ hr
      | succ w => exact ⟨⟨by omega,by positivity⟩,ht,hr⟩
    | digits pos left v =>
      cases left with
      | zero => exact pushAddress_fits _ _ _ _ _ _ hr
      | succ j =>
        obtain ⟨hleft,hv⟩ := hp
        have hbits : w-(j+1) = (w-(j+1+1))+1 := by omega
        exact ⟨⟨by omega,hbits ▸ shiftBit_fits hv b⟩,ht,hr⟩

def scanFits {σ : Type} (W : ℕ) : Scan σ → Prop
  | .width k _ => k ≤ W
  | .cells w rem v _ => w ≤ W ∧ rem < w ∧ v < 2 ^ (w-(rem+1))
  | .rows w n state => w ≤ W ∧ n < 2^w ∧ bodyFits n w state

def pastWidth {σ : Type} : Scan σ → Prop
  | .width .. => False
  | _ => True

theorem scanBit_fits_after_width {σ : Type} (use : Consume σ) (W : ℕ) (s : Scan σ) (b : Bool)
    (h : scanFits W s) (hw : pastWidth s) : scanFits W (scanBit use s b) ∧ pastWidth (scanBit use s b) := by
  cases s with
  | width => contradiction
  | rows w n state =>
    exact ⟨⟨h.1,h.2.1,bodyBit_fits use n w state b h.2.2⟩,trivial⟩
  | cells w rem acc out =>
    obtain ⟨hW,hr,hv⟩ := h
    cases rem with
    | zero =>
      have he : w-(0+1)+1 = w := by omega
      exact ⟨⟨hW,he ▸ shiftBit_fits hv b,⟨trivial,by simp,by simp⟩⟩,trivial⟩
    | succ k =>
      have he : w-(k+1) = w-(k+1+1)+1 := by omega
      exact ⟨⟨hW,by omega,he ▸ shiftBit_fits hv b⟩,trivial⟩

theorem scanBits_fits_after_width {σ : Type} (use : Consume σ) (W : ℕ) (s : Scan σ)
    (bits : List Bool) (h : scanFits W s) (hw : pastWidth s) :
    scanFits W (bits.foldl (scanBit use) s) := by
  induction bits generalizing s with
  | nil => exact h
  | cons a _ ih =>
    obtain ⟨hs,ha⟩ := scanBit_fits_after_width use W s a h hw
    exact ih _ hs ha

private theorem leadingOnes_frame {σ : Type} (use : Consume σ) (i k : ℕ) (out : σ) :
    (List.replicate k true).foldl (scanBit use) (.width i out) = .width (i+k) out := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have H : scanBit use (.width i out) true = .width (i+1) out := by cases i <;> rfl
    rw [List.replicate_succ,List.foldl_cons,H,ih]
    congr 1
    omega

theorem scanPrefix_fits {σ : Type} (use : Consume σ) (n w k : ℕ) (xs : List Record) (out : σ) :
    scanFits w (((streamBits n w xs).take k).foldl (scanBit use) (startScan out)) := by
  have he : streamBits n w xs = List.replicate w true ++
      false :: (encode w n ++ xs.bind (recordBits w)) := by
    simp [streamBits,rowHeader,unary,List.append_assoc]
  rw [he,List.take_append_eq_append_take,List.take_replicate,List.length_replicate,List.foldl_append,
    startScan,leadingOnes_frame,Nat.zero_add]
  by_cases hk : k ≤ w
  · rw [show k-w = 0 by omega,min_eq_left hk]
    exact hk
  · rw [min_eq_right (by omega),show k-w = k-w-1+1 by omega,List.take,List.foldl_cons]
    apply scanBits_fits_after_width
    · cases w <;> simp [scanBit,scanFits,bodyFits,phaseFits,startBody]
    · cases w <;> trivial

def phaseWords : Phase → List ℕ
  | .tag => []
  | .sign => []
  | .digits _ k v => [k,v]

def bodyWords {σ : Type} : Body σ → List ℕ
  | .bad => []
  | .done ph t _ => phaseWords ph ++ t.map Prod.snd

def scanWords {σ : Type} : Scan σ → List ℕ
  | .width k _ => [k]
  | .cells w k v _ => [w,k,v]
  | .rows w n s => w::n::bodyWords s

theorem bounded_scan_words {σ : Type} (W : ℕ) (st : Scan σ) (h : scanFits W st) :
    (scanWords st).length ≤ 7 ∧ ∀ v ∈ scanWords st, v ≤ W ∨ v < 2^W := by
  cases st with
  | width k s =>
    have hk : k ≤ W := h
    simp [scanWords,hk]
  | cells w k v s =>
    obtain ⟨hw,hk,hv⟩ := h
    have H := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w-(k+1) ≤ W)
    simp [scanWords,hw,show k ≤ W by omega,hv.trans_le H]
  | rows w n s =>
    obtain ⟨hw,hn,hs⟩ := h
    have hi := hn.trans_le (Nat.pow_le_pow_right (by decide) hw)
    change (w::n::bodyWords s).length ≤ 7 ∧ _
    have hb : (bodyWords s).length ≤ 5 ∧ ∀ v ∈ bodyWords s, v ≤ W ∨ v < 2^W := by
      cases s with
      | bad => simp [bodyWords]
      | done ph t out =>
        obtain ⟨hp,ht,hr⟩ := hs
        have HT : ∀ v ∈ t.map Prod.snd, v < 2^W := by
          intro v hv
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
          exact (hr a ha).trans hi
        cases ph with
        | tag | sign => exact ⟨by simp [bodyWords,phaseWords]; omega,fun v hv => Or.inr (HT v hv)⟩
        | digits pos k v =>
          obtain ⟨hk,hv⟩ := hp
          have H := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w-(k+1) ≤ W)
          exact ⟨by simp [bodyWords,phaseWords]; omega,by
            simp only [bodyWords,phaseWords,List.cons_append,List.nil_append,List.forall_mem_cons]
            exact ⟨Or.inl (by omega),Or.inr (hv.trans_le H),fun a ha => Or.inr (HT a ha)⟩⟩
    exact ⟨by simp; omega,by simpa only [scanWords,List.forall_mem_cons] using
      show (w ≤ W ∨ w < 2^W) ∧ (n ≤ W ∨ n < 2^W) ∧ _ from ⟨Or.inl hw,Or.inr hi,hb.2⟩⟩

def scanWorkspace {σ : Type} (W : ℕ) (s : Scan σ) : List Bool :=
  ((scanWords s).map (encode (W+W.size+1))).join

theorem scanWorkspace_fits {σ : Type} (use : Consume σ) (n w k : ℕ) (xs : List Record) (out : σ) :
    let s := ((streamBits n w xs).take k).foldl (scanBit use) (startScan out)
    (scanWorkspace w s).length ≤ 7*(w+w.size+1) ∧
      ∀ v ∈ scanWords s, v < 2 ^ (w+w.size+1) := by
  dsimp only
  let s := ((streamBits n w xs).take k).foldl (scanBit use) (startScan out)
  obtain ⟨hl,hw⟩ := bounded_scan_words w s (scanPrefix_fits use n w k xs out)
  refine ⟨?_,?_⟩
  · unfold scanWorkspace
    rw [join_length_uniform _ (w+w.size+1),List.length_map]
    · exact Nat.mul_le_mul_right _ hl
    · intro l hl
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
      exact encode_length _ _
  · intro v hv
    rcases hw v hv with h|h
    · exact ((Nat.size_le_size h).trans (by omega : w.size ≤ w+w.size+1)) |> Nat.size_le.mp
    · exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end Grid.RowBridge
