import Grid.CookBitSigned

/-! Charges for the Boolean-word signed writer and its record loops. -/
namespace Grid.Pipeline.Binary
open Complexity.Stream Complexity.CookTableau
open Scan (appendCharge)

private def bindCharge (count price : ℕ) := count*(3*price+2)+1

private theorem bind_total {α β : Type} (xs : List α) (f : α → Scan (List β))
    (K : ℕ) (h : ∀ a ∈ xs, (f a).total ≤ K) :
    (Scan.bind xs f).total ≤ bindCharge xs.length K := by
  have hv := Scan.bind_visits xs f K K (fun a ha => by
    have hh := h a ha
    unfold Scan.total at hh
    omega)
  have hl : (Scan.bind xs f).value.length ≤ xs.length*K := by
    rw [Scan.bind_value]
    refine bind_length_le xs (fun a ha => ?_)
    exact (Nat.le_add_left _ _).trans (h a ha)
  unfold Scan.total bindCharge
  rw [show 3*K+2 = (K+K+2)+K by omega,Nat.mul_add]
  omega

def signedLitCharge (w N : ℕ) : ℕ := 34*(wordPrice (34*(N+1))+1)+4*w+5

theorem signedLiteral_total (w : ℕ) (f : WordFile) (sign : Bool) (e : Expr)
    {N : ℕ} (hf : ∀ r, (f r).length ≤ N) (he : e.cost ≤ 34) :
    (signedLiteral w f sign e).total ≤ signedLitCharge w N := by
  have hwidth := (signedExpr_width f e N hf).trans (Nat.mul_le_mul_right (N+1) he)
  have hc := (signedExpr f e).encode_visits
  rw [signedExpr_nodes] at hc
  have hbound : e.cost*(wordPrice (signedExpr f e).width+1) ≤
      34*(wordPrice (34*(N+1))+1) := by
    unfold wordPrice
    gcongr
  have hl : (signedLiteral w f sign e).value.length = w+2 := by
    rw [signedLiteral_value,Complexity.Stream.literal_length]
  unfold Scan.total signedLitCharge
  rw [hl]
  simp only [signedLiteral,writeAddress_visits]
  omega

def signedBlockCharge (w N : ℕ) : ℕ :=
  let L := bindCharge 3 (signedLitCharge w N)
  appendCharge (appendCharge L L) 2+1

theorem signedBlock_total (w : ℕ) (f : WordFile) (b : Block) {N : ℕ}
    (hf : ∀ r, (f r).length ≤ N) (hl : b.pos.length+b.neg.length ≤ 3)
    (he : ∀ e ∈ b.pos ++ b.neg, e.cost ≤ 34) :
    (signedBlock w f b).total ≤ signedBlockCharge w N := by
  have hp := bind_total b.pos (signedLiteral w f true) (signedLitCharge w N) (fun e hm =>
    signedLiteral_total w f true e hf (he e (List.mem_append.mpr (Or.inl hm))))
  have hn := bind_total b.neg (signedLiteral w f false) (signedLitCharge w N) (fun e hm =>
    signedLiteral_total w f false e hf (he e (List.mem_append.mpr (Or.inr hm))))
  have hpos : (Scan.bind b.pos (signedLiteral w f true)).total ≤ bindCharge 3 (signedLitCharge w N) := by
    refine hp.trans ?_
    unfold bindCharge
    gcongr
    omega
  have hneg : (Scan.bind b.neg (signedLiteral w f false)).total ≤ bindCharge 3 (signedLitCharge w N) := by
    refine hn.trans ?_
    unfold bindCharge
    gcongr
    omega
  have hb := Scan.append_total (Scan.append_total hpos hneg)
    (show (⟨[false],1⟩ : Scan (List Bool)).total ≤ 2 from le_rfl)
  unfold signedBlock signedBlockCharge
  change _ ≤ _
  dsimp only [Scan.total] at hb ⊢
  omega

def signedRecordCharge (w N : ℕ) : ℕ := bindCharge 2 (signedBlockCharge w N)

theorem signedRecord_total (w : ℕ) (r : WordRecord) {N : ℕ}
    (hf : ∀ k, (r.2 k).length ≤ N) :
    (signedRecord w r).total ≤ signedRecordCharge w N := by
  have h := rawRecord_shape (forgetRecord r)
  have hc : (code r.1).length ≤ 2 := by simpa [rawRecord,forgetRecord] using h.1
  refine (bind_total _ _ _ (fun b hb => signedBlock_total w r.2 b hf ?_ ?_)).trans ?_
  · have hh := h.2 (rawTerm (forgetFile r.2) b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
    simpa [rawTerm] using hh
  · intro e he
    have h₁ := member_bound (fun d => d.cost+1) he
    have h₂ := member_bound (fun b => 1+((b.pos++b.neg).map (fun d => d.cost+1)).sum) hb
    have h₃ := fixed_cost r.1
    unfold work at h₃
    dsimp only at h₁ h₂
    omega
  · unfold signedRecordCharge bindCharge
    gcongr

def signedStreamCharge (w N K : ℕ) : ℕ := 5*w+3+bindCharge K (signedRecordCharge w N)

theorem signedStream_visits (cells w : ℕ) (rs : List WordRecord)
    {N K : ℕ} (hl : rs.length ≤ K) (hf : ∀ r ∈ rs, ∀ k, (r.2 k).length ≤ N) :
    (signedStream cells w rs).visits ≤ signedStreamCharge w N K := by
  have h := bind_total rs (signedRecord w) (signedRecordCharge w N) (fun r hr =>
    signedRecord_total w r (hf r hr))
  have hz : (Scan.bind rs (signedRecord w)).visits ≤ bindCharge K (signedRecordCharge w N) := by
    refine ((Scan.visits_le_total _).trans h).trans ?_
    unfold bindCharge
    gcongr
  unfold signedStream signedStreamCharge
  simp only [writeAddress_visits]
  omega

end Grid.Pipeline.Binary
