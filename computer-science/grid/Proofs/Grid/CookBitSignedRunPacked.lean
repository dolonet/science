import Grid.CookBitSignedRun
import Grid.CookBitSignedRunRead

/-! The writer charges traversal of the six-register record independently
of its arithmetic. The byte stream is the same as the standard writer's. -/
namespace Grid.Pipeline.Binary
open Complexity.Stream Complexity.CookTableau

private theorem scanBindSame {α β : Type} (xs : List α) (f g : α → Scan (List β))
    (h : ∀ a ∈ xs, (f a).value = (g a).value) :
    (Scan.bind xs f).value = (Scan.bind xs g).value := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [Scan.bind,h a (List.mem_cons_self _ _),ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

private theorem scanBindExtra {α β : Type} (xs : List α) (f g : α → Scan (List β)) (D : ℕ)
    (h : ∀ a ∈ xs, (f a).value = (g a).value ∧ (f a).visits ≤ (g a).visits+D) :
    (Scan.bind xs f).visits ≤ (Scan.bind xs g).visits+xs.length*D := by
  induction xs with
  | nil => simp [Scan.bind]
  | cons a xs ih =>
    have hh := h a (List.mem_cons_self _ _)
    have ht := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    simp only [Scan.bind,hh.1,List.length_cons,Nat.succ_eq_add_one,Nat.add_mul,one_mul]
    omega

def signedPackedLiteral (w : ℕ) (f : WordFile) (sign : Bool) (e : Expr) : Scan (List Bool) :=
  let word := signedPackedExpr f e
  let addr := writeAddress w word.value []
  ⟨true :: sign :: addr.value,word.visits+addr.visits+2⟩

@[simp] theorem signedPackedLiteral_value (w : ℕ) (f : WordFile) (sign : Bool) (e : Expr) :
    (signedPackedLiteral w f sign e).value = (signedLiteral w f sign e).value := by
  simp only [signedPackedLiteral,signedLiteral,signedPackedExpr_value]

theorem signedPackedLiteral_extra (w : ℕ) (f : WordFile) (sign : Bool) (e : Expr)
    {U : ℕ} (h : ∀ r, (f r).length ≤ U) (he : e.cost ≤ 34) :
    (signedPackedLiteral w f sign e).visits ≤
      (signedLiteral w f sign e).visits+34*signedFieldCharge U := by
  have hc := signedPackedExpr_cost f e U h
  have hD := Nat.mul_le_mul_right (signedFieldCharge U) he
  simp only [signedPackedLiteral,signedLiteral,signedPackedExpr_value]
  omega

def signedPackedBlock (w : ℕ) (f : WordFile) (b : Block) : Scan (List Bool) :=
  let pos := Scan.bind b.pos (signedPackedLiteral w f true)
  let neg := Scan.bind b.neg (signedPackedLiteral w f false)
  let bits := Scan.append (Scan.append pos neg) ⟨[false],1⟩
  ⟨bits.value,bits.visits+1⟩

@[simp] theorem signedPackedBlock_value (w : ℕ) (f : WordFile) (b : Block) :
    (signedPackedBlock w f b).value = (signedBlock w f b).value := by
  simp only [signedPackedBlock,signedBlock,Scan.append_value,Scan.bind_value,signedPackedLiteral_value]

theorem signedPackedBlock_extra (w : ℕ) (f : WordFile) (b : Block) {U : ℕ}
    (h : ∀ r, (f r).length ≤ U) (hb : b.pos.length+b.neg.length ≤ 3)
    (he : ∀ e ∈ b.pos ++ b.neg, e.cost ≤ 34) :
    (signedPackedBlock w f b).visits ≤ (signedBlock w f b).visits+3*(34*signedFieldCharge U) := by
  let P := signedPackedLiteral w f
  let S := signedLiteral w f
  let D := 34*signedFieldCharge U
  have hp := scanBindExtra b.pos (P true) (S true) D
    (fun e hm => ⟨signedPackedLiteral_value ..,signedPackedLiteral_extra _ _ _ _ h
      (he e (List.mem_append.mpr (Or.inl hm)))⟩)
  have hn := scanBindExtra b.neg (P false) (S false) D
    (fun e hm => ⟨signedPackedLiteral_value ..,signedPackedLiteral_extra _ _ _ _ h
      (he e (List.mem_append.mpr (Or.inr hm)))⟩)
  have hpv := scanBindSame b.pos (P true) (S true) (fun e _ => signedPackedLiteral_value ..)
  have hnv := scanBindSame b.neg (P false) (S false) (fun e _ => signedPackedLiteral_value ..)
  have hmax := Nat.mul_le_mul_right D hb
  rw [Nat.add_mul] at hmax
  change (Scan.append (Scan.append (Scan.bind b.pos (P true)) (Scan.bind b.neg (P false))) ⟨[false],1⟩).visits+1 ≤
    (Scan.append (Scan.append (Scan.bind b.pos (S true)) (Scan.bind b.neg (S false))) ⟨[false],1⟩).visits+1+3*D
  simp only [Scan.append, hpv, hnv]
  omega

def signedPackedRecord (w : ℕ) (r : WordRecord) : Scan (List Bool) :=
  Scan.bind (code r.1) (signedPackedBlock w r.2)

@[simp] theorem signedPackedRecord_value (w : ℕ) (r : WordRecord) :
    (signedPackedRecord w r).value = (signedRecord w r).value := by
  simp only [signedPackedRecord,signedRecord,Scan.bind_value,signedPackedBlock_value]

def signedPackedExtra (U : ℕ) := 2*(3*(34*signedFieldCharge U))

theorem signedPackedRecord_extra (w : ℕ) (r : WordRecord) {U : ℕ}
    (h : ∀ k, (r.2 k).length ≤ U) :
    (signedPackedRecord w r).visits ≤ (signedRecord w r).visits+signedPackedExtra U := by
  have hs := rawRecord_shape (forgetRecord r)
  have hc : (code r.1).length ≤ 2 := by simpa [rawRecord,forgetRecord] using hs.1
  unfold signedPackedRecord signedRecord signedPackedExtra
  refine (scanBindExtra _ _ _ _ (fun b hb => ⟨signedPackedBlock_value ..,?_⟩)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)
  apply signedPackedBlock_extra w r.2 b h
  · have hh := hs.2 (rawTerm (forgetFile r.2) b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
    simpa [rawTerm] using hh
  · intro e he
    have h₁ := member_bound (fun d => d.cost+1) he
    have h₂ := member_bound (fun b => 1+((b.pos++b.neg).map (fun d => d.cost+1)).sum) hb
    have h₃ := fixed_cost r.1
    unfold work at h₃
    dsimp only at h₁ h₂
    omega

def signedPackedStream (out : PreparedSigned) : Scan (List Bool) :=
  let w := out.header.width
  let head := writeAddress w out.header.cells []
  let body := Scan.bind out.records (signedPackedRecord w)
  ⟨ScanDigits.unary w ++ head.value ++ body.value,2*w+2+head.visits+body.visits⟩

@[simp] theorem signedPackedStream_value (out : PreparedSigned) :
    (signedPackedStream out).value = (signedPreparedStream out).value := by
  simp only [signedPackedStream,signedPreparedStream,Scan.bind_value,signedPackedRecord_value]

theorem signedPackedStream_extra (out : PreparedSigned) {U : ℕ}
    (H : ∀ r ∈ out.records, ∀ k, (r.2 k).length ≤ U) :
    (signedPackedStream out).visits ≤
      (signedPreparedStream out).visits+out.records.length*signedPackedExtra U := by
  have h := scanBindExtra out.records (signedPackedRecord out.header.width)
    (signedRecord out.header.width) (signedPackedExtra U)
    (fun r hr => ⟨signedPackedRecord_value ..,signedPackedRecord_extra _ _ (H r hr)⟩)
  simp only [signedPackedStream,signedPreparedStream]
  omega

end Grid.Pipeline.Binary
