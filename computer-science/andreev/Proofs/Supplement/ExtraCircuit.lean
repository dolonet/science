import ReadableTable

namespace Andreev.Network

open DG285.Grid (Node compute predecessor)

private def relabel {n n' j : ℕ} (f : Fin n → Fin n') : Node n j → Node n' j
  | .input a => .input (f a)
  | .constant b => .constant b
  | .unary p g => .unary p g
  | .binary p q g => .binary p q g

private theorem relabel_input {n n' j : ℕ} (f : Fin n → Fin n')
    (v : Node n j) (a : Fin n') (h : relabel f v = .input a) :
    ∃ i, v = .input i ∧ f i = a := by
  cases v with
  | input i => exact ⟨i, rfl, Node.input.inj h⟩
  | constant => cases h
  | unary => cases h
  | binary => cases h

private theorem compute_relabel {n n' j : ℕ} (f : Fin n → Fin n')
    (v : Node n j) (b : Fin n' → Bool) (g : Fin j → Bool) :
    compute (relabel f v) b g = compute v (b ∘ f) g := by
  cases v <;> rfl

private theorem eval_relabel_prefix {n n' m t : ℕ} (c : RawCircuit n m)
    (d : RawCircuit n' t) (h : m ≤ t) (f : Fin n → Fin n')
    (hn : ∀ j, d.node (Fin.castLE h j) = relabel f (c.node j))
    (b : Fin n' → Bool) (j : Fin m) :
    d.eval b (Fin.castLE h j) = c.eval (b ∘ f) j := by
  rw [RawCircuit.eval, RawCircuit.eval, hn, compute_relabel]
  apply congrArg (compute (c.node j) (b ∘ f))
  funext p
  exact eval_relabel_prefix c d h f hn b (predecessor j p)
termination_by j.val
decreasing_by exact p.isLt

private def withFlag {n m : ℕ} (c : RawCircuit n m) : RawCircuit (n + 1) (m + 1) where
  node := Fin.lastCases (.input (Fin.last n)) (fun j => relabel Fin.castSucc (c.node j))
  input := Fin.lastCases (Fin.last m) (fun a => (c.input a).castSucc)
  input_node := by
    refine Fin.lastCases ?_ ?_
    · dsimp only
      rw [Fin.lastCases_last, Fin.lastCases_last]
    · intro a
      dsimp only
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, c.input_node]
      rfl
  node_input := by
    refine Fin.lastCases ?_ ?_
    · intro a h
      dsimp only at h ⊢
      rw [Fin.lastCases_last] at h
      rw [← Node.input.inj h, Fin.lastCases_last]
    · intro j a h
      dsimp only at h ⊢
      rw [Fin.lastCases_castSucc] at h
      obtain ⟨i, hi, rfl⟩ := relabel_input Fin.castSucc (c.node j) a h
      rw [Fin.lastCases_castSucc, c.node_input j i hi]
  output := Fin.last m

private theorem eval_withFlag_prefix {n m : ℕ} (c : RawCircuit n m)
    (b : Fin (n + 1) → Bool) (j : Fin m) :
    (withFlag c).eval b j.castSucc = c.eval (b ∘ Fin.castSucc) j :=
  eval_relabel_prefix c (withFlag c) (Nat.le_succ m) Fin.castSucc
    (fun i => by
      change (withFlag c).node i.castSucc = relabel Fin.castSucc (c.node i)
      simp only [withFlag, Fin.lastCases_castSucc]) b j

private theorem eval_input {n m : ℕ} (c : RawCircuit n m) (b : Fin n → Bool) (a : Fin n) :
    c.eval b (c.input a) = b a := by
  rw [RawCircuit.eval, c.input_node]
  rfl

private def appendBinary {n m : ℕ} (c : RawCircuit n m)
    (p q : Fin m) (op : Bool → Bool → Bool) : RawCircuit n (m + 1) where
  node := Fin.lastCases (.binary p q op) c.node
  input a := (c.input a).castSucc
  input_node a := by
    simpa only [Fin.lastCases_castSucc] using c.input_node a
  node_input := by
    refine Fin.lastCases ?_ ?_
    · intro a h
      dsimp only at h ⊢
      rw [Fin.lastCases_last] at h
      cases h
    · intro j a h
      dsimp only at h ⊢
      rw [Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc (c.node_input j a h)
  output := Fin.last m

private theorem relabel_id {n j : ℕ} (v : Node n j) : relabel id v = v := by
  cases v <;> rfl

private theorem eval_append_prefix {n m : ℕ} (c : RawCircuit n m) (p q : Fin m)
    (op : Bool → Bool → Bool) (b : Fin n → Bool) (j : Fin m) :
    (appendBinary c p q op).eval b j.castSucc = c.eval b j :=
  eval_relabel_prefix c (appendBinary c p q op) (Nat.le_succ m) id
    (fun i => (Fin.lastCases_castSucc i).trans (relabel_id _).symm) b j

private theorem eval_append_output {n m : ℕ} (c : RawCircuit n m) (p q : Fin m)
    (op : Bool → Bool → Bool) (b : Fin n → Bool) :
    (appendBinary c p q op).eval b (Fin.last m) = op (c.eval b p) (c.eval b q) := by
  rw [RawCircuit.eval]
  have hn : (appendBinary c p q op).node (Fin.last m) = .binary p q op :=
    Fin.lastCases_last
  rw [hn]
  change op ((appendBinary c p q op).eval b p.castSucc)
    ((appendBinary c p q op).eval b q.castSucc) = _
  rw [eval_append_prefix, eval_append_prefix]

/-- Accumulate the disjunction of the initial output and the first `r` input bits. -/
private def scan {n s : ℕ} (c : RawCircuit (n + 1) s) :
    (r : ℕ) → r ≤ n → RawCircuit (n + 1) (s + r)
  | 0, _ => c
  | r + 1, hr =>
    let d := scan c r (by omega)
    appendBinary d d.output (d.input (Fin.castSucc ⟨r, hr⟩)) Bool.or

private theorem eval_scan_prefix {n s : ℕ} (c : RawCircuit (n + 1) s)
    (r : ℕ) (hr : r ≤ n) (b : Fin (n + 1) → Bool) (j : Fin s) :
    (scan c r hr).eval b (Fin.castLE (Nat.le_add_right s r) j) = c.eval b j := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have h : r ≤ n := by omega
    let d := scan c r h
    change (appendBinary d _ _ Bool.or).eval b (Fin.castLE _ j) = _
    have hj : Fin.castLE (Nat.le_add_right s (r + 1)) j =
        (Fin.castLE (Nat.le_add_right s r) j).castSucc := rfl
    rw [hj, eval_append_prefix, ih]

private theorem eval_scan_false {n s : ℕ} (c : RawCircuit (n + 1) s)
    (r : ℕ) (hr : r ≤ n) (b : Fin (n + 1) → Bool) :
    (scan c r hr).eval b (scan c r hr).output = false ↔
      c.eval b c.output = false ∧ ∀ i : Fin n, i.val < r → b i.castSucc = false := by
  induction r with
  | zero => simp [scan]
  | succ r ih =>
    have h : r ≤ n := by omega
    let d := scan c r h
    change (appendBinary d _ _ Bool.or).eval b (Fin.last (s + r)) = false ↔ _
    rw [eval_append_output, eval_input, Bool.or_eq_false_iff, ih h]
    constructor
    · rintro ⟨⟨hc, hold⟩, hbit⟩
      refine ⟨hc, fun i hi => ?_⟩
      by_cases hil : i.val < r
      · exact hold i hil
      · have he : i = ⟨r, hr⟩ := by
          apply Fin.ext
          change i.val = r
          omega
        simpa only [he] using hbit
    · rintro ⟨hc, hb⟩
      exact ⟨⟨hc, fun i hi => hb i (Nat.lt_trans hi (Nat.lt_succ_self r))⟩,
        hb ⟨r, hr⟩ (Nat.lt_succ_self r)⟩

private def withExtra {n m : ℕ} (c : RawCircuit n m) :
    RawCircuit (n + 1) (m + 1 + n + 2) :=
  let d := scan (withFlag c) n (Nat.le_refl n)
  let original := Fin.castLE (Nat.le_add_right (m + 1) n) c.output.castSucc
  let flagged := appendBinary d (d.input (Fin.last n)) original Bool.and
  appendBinary flagged flagged.output d.output.castSucc (fun a z => a || !z)

private theorem accepted_withExtra {n m : ℕ} (c : RawCircuit n m)
    (b : Fin (n + 1) → Bool) :
    (withExtra c).accepted b ↔
      if b (Fin.last n) then c.accepted (b ∘ Fin.castSucc)
      else ∀ i : Fin n, b i.castSucc = false := by
  let d := scan (withFlag c) n (Nat.le_refl n)
  let original := Fin.castLE (Nat.le_add_right (m + 1) n) c.output.castSucc
  let flagged := appendBinary d (d.input (Fin.last n)) original Bool.and
  have hany : d.eval b d.output = false ↔
      b (Fin.last n) = false ∧ ∀ i : Fin n, b i.castSucc = false := by
    change (scan (withFlag c) n _).eval b _ = false ↔ _
    rw [eval_scan_false]
    have hi : (withFlag c).input (Fin.last n) = (withFlag c).output := by
      simp only [withFlag, Fin.lastCases_last]
    have hflag : (withFlag c).eval b (withFlag c).output = b (Fin.last n) := by
      rw [← hi, eval_input]
    simp only [hflag, Fin.isLt, forall_const]
  have horiginal : d.eval b original = c.eval (b ∘ Fin.castSucc) c.output :=
    (eval_scan_prefix (withFlag c) n (Nat.le_refl n) b c.output.castSucc).trans
      (eval_withFlag_prefix c b c.output)
  change (appendBinary flagged _ _ _).eval b
      (Fin.last (m + 1 + n + 1)) = true ↔ _
  rw [eval_append_output, eval_append_prefix]
  change ((appendBinary d _ _ _).eval b (Fin.last (m + 1 + n)) ||
    !d.eval b d.output) = true ↔ _
  rw [eval_append_output, eval_input, horiginal, Bool.or_eq_true, Bool.not_eq_true', hany]
  cases hb : b (Fin.last n) <;> simp [hb, RawCircuit.accepted]

private def extraEquiv {n m : ℕ} (c : RawCircuit n m) :
    {b // (withExtra c).accepted b} ≃ Option {b // c.accepted b} where
  toFun b :=
    if h : b.val (Fin.last n) = true then
      some ⟨b.val ∘ Fin.castSucc, by simpa [h] using (accepted_withExtra c b.val).mp b.prop⟩
    else none
  invFun a :=
    match a with
    | none => ⟨Fin.snoc (fun _ : Fin n => false) false, by simp [accepted_withExtra]⟩
    | some b => ⟨Fin.snoc b.val true, by
        simpa [accepted_withExtra, Fin.snoc_comp_castSucc] using b.prop⟩
  left_inv b := by
    have hacc := (accepted_withExtra c b.val).mp b.prop
    cases hb : b.val (Fin.last n) with
    | false =>
      simp only [hb, Bool.false_eq_true, dif_neg, not_false_eq_true, if_false] at hacc ⊢
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simpa only [Fin.snoc_last] using hb.symm
      · intro j
        simpa only [Fin.snoc_castSucc] using (hacc j).symm
    | true =>
      simp only [hb, dif_pos rfl]
      apply Subtype.ext
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simpa only [Fin.snoc_last] using hb.symm
      · intro j
        exact Fin.snoc_castSucc (α := fun _ => Bool) true (b.val ∘ Fin.castSucc) j
  right_inv a := by
    cases a with
    | none => simp [Fin.snoc_last]
    | some b =>
      simp only [Fin.snoc_last, dif_pos rfl, dif_pos trivial, Option.some.injEq]
      exact Subtype.ext (Fin.snoc_comp_castSucc (f := b.val) (a := true))

/-- Add one accepted assignment while preserving a bijection on the original accepted inputs. -/
theorem extra_circuit {n m : ℕ} (c : RawCircuit n m) :
    ∃ t ≤ 4 * (m + 1), ∃ d : RawCircuit (n + 1) t,
      Nonempty ({b // d.accepted b} ≃ Option {b // c.accepted b}) := by
  have hinj : Function.Injective c.input := by
    intro i j h
    exact Node.input.inj ((c.input_node i).symm.trans (h ▸ c.input_node j))
  have hnm : n ≤ m := by simpa using Fintype.card_le_of_injective c.input hinj
  exact ⟨m + 1 + n + 2, by omega, withExtra c, ⟨extraEquiv c⟩⟩

#print axioms extra_circuit

end Andreev.Network
