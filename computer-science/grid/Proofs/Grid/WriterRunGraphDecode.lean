import Grid.WriterRunGraphALU

/-! Three bounded divisions decode one graph label. A work digit is
read by the same descending mixed-radix loop as the existing graph
checker, using the common word power and division routines. -/
namespace Grid.WriterRun.Graph
open Grid.LogGraph Grid.LogGraph.Run Grid.LogGraph.Tape Program
variable {states alphabet : ℕ}

def splitProgram {w u v : ℕ} (a : Word w) (base : Exact w v) : Program w (Option (Fin u × Fin v)) :=
  (GraphALU.div a base.val).thenDo (fun (q,r) =>
    GraphALU.hold [q,r,base.val] (.compute (fun _ =>
      if h : q.val < u ∧ r.val < v then some (⟨q.val,h.1⟩,⟨r.val,h.2⟩) else none)))

theorem splitProgram_value {w u v : ℕ} (hw : 0 < w) (base : Exact w v)
    (a : Fin (u*v)) (ha : a.val < 2^w) :
    (splitProgram (u:=u) ⟨a.val,ha⟩ base).value = some (Grid.LogGraph.Run.split hw base a ha) := by
  have hv : 0 < base.val.val := by
    rw [base.property]
    by_contra hn
    have he : v = 0 := by omega
    have hh := a.isLt
    simp [he] at hh
  rw [splitProgram,value_then,GraphALU.div_value hw _ _ hv]
  let z := divMod hw ⟨a.val,ha⟩ base.val hv
  have H : z.1.val < u ∧ z.2.val < v := by
    simp only [z,divMod_quot,divMod_rem,base.property]
    exact ⟨(finProdFinEquiv.symm a).1.isLt,Nat.mod_lt _ (base.property ▸ hv)⟩
  change (if h : z.1.val < u ∧ z.2.val < v then some (@Fin.mk u z.1.val h.1,@Fin.mk v z.2.val h.2)
    else none) = _
  exact dif_pos H

theorem splitProgram_within {w u v : ℕ} (a : Word w) (base : Exact w v) :
    Within (splitProgram (u:=u) a base) (8*w+1) := by
  apply then_within (GraphALU.div_within _ _)
  obtain ⟨q,r⟩ := (GraphALU.div a base.val).value
  apply widen (GraphALU.hold_within [q,r,base.val] _ (compute_within _))
  simp
  omega

def unpackProgram (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (i : Fin (configCount M n)) : Program (wordBits M n) (Option (Raw M n)) :=
  let wi : Word (wordBits M n) := ⟨i.val,i.isLt.trans (radix_fit M n).2.2⟩
  bindOption (splitProgram (u:=states) wi L.inputRadix) (fun (s,x) =>
    let ws : Word (wordBits M n) := ⟨s.val,s.isLt.trans (scalar_fit M n _ (by simp))⟩
    let wx : Word (wordBits M n) := ⟨x.val,x.isLt.trans (radix_fit M n).2.1⟩
    bindOption (GraphALU.hold [ws] (splitProgram (u:=n+2) wx L.workRadix)) (fun (p,a) =>
      let wp : Word (wordBits M n) := ⟨p.val,p.isLt.trans (scalar_fit M n _ (by simp))⟩
      let wa : Word (wordBits M n) := ⟨a.val,a.isLt.trans (radix_fit M n).1⟩
      bindOption (GraphALU.hold [ws,wp] (splitProgram (u:=workSize M n) wa L.tapeRadix)) (fun (j,t) =>
        .done (some (s,p,j,t)))))

theorem unpackProgram_value (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (i : Fin (configCount M n)) : (unpackProgram M n L i).value = some (unpack M n L i) := by
  simp only [unpackProgram,value_bindOption,GraphALU.hold_value,splitProgram_value (width_pos M n),
    Option.some_bind,unpack]
  rfl

set_option maxHeartbeats 1000000 in
theorem unpackProgram_within (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (i : Fin (configCount M n)) : Within (unpackProgram M n L i) (10*wordBits M n+1) := by
  apply bindOption_within
  · exact widen (splitProgram_within _ _) (by omega)
  · intro p _
    obtain ⟨s,x⟩ := p
    apply bindOption_within
    · apply widen (GraphALU.hold_within [_] _ (splitProgram_within _ _))
      simp only [List.length_cons,List.length_nil]
      omega
    · intro p _
      obtain ⟨p,a⟩ := p
      apply bindOption_within
      · apply widen (GraphALU.hold_within [_,_] _ (splitProgram_within _ _))
        simp only [List.length_cons,List.length_nil]
        omega
      · exact fun _ _ => widen (done_within _) (Nat.zero_le _)

def nodeProgram (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (i : Fin (vertexCount M n)) : Program (wordBits M n) (Option (Raw M n)) :=
  Fin.cases (.done none) (unpackProgram M n L) i

theorem nodeProgram_value (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (i : Fin (vertexCount M n)) : (nodeProgram M n L i).value = node M n L i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ a => exact unpackProgram_value M n L a

theorem nodeProgram_within (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (i : Fin (vertexCount M n)) : Within (nodeProgram M n L i) (10*wordBits M n+1) := by
  cases i using Fin.cases with
  | zero => exact widen (done_within _) (Nat.zero_le _)
  | succ i => exact unpackProgram_within M n L i

def cellProgram {w alphabet : ℕ} (hw : 0 < w) (a : Exact w alphabet) :
    ℕ → Word w → ℕ → Program w (Option (Fin alphabet))
  | 0,_,_ => .done none
  | l+1,t,i =>
    let j : Word w := ⟨i % 2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    (GraphALU.hold [t,j] (GraphALU.pow a.val (one hw) l)).thenDo (fun radix =>
      (GraphALU.hold [j] (GraphALU.div t radix)).thenDo (fun (hi,lo) =>
        match i with
        | 0 => if h : hi.val < alphabet then .done (some ⟨hi.val,h⟩) else .done none
        | j+1 => cellProgram hw a l lo j))

theorem cellProgram_value {w alphabet : ℕ} (hw : 0 < w) (a : Exact w alphabet)
    (l : ℕ) (hl : l < 2^w) (h : ∀ j ≤ l, alphabet^j < 2^w)
    (t : Fin (alphabet^l)) (i : Fin l) :
    (cellProgram hw a l ⟨t.val,t.isLt.trans (h _ le_rfl)⟩ i.val).value =
      some (cellDigit hw a l hl h t i) := by
  induction l with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    have hb : 0 < alphabet := by
      by_contra hn
      have hz : alphabet = 0 := by omega
      have ht := t.isLt
      simp [hz] at ht
    have H := h l (Nat.le_succ _)
    have hk : l < 2^w := (Nat.lt_succ_self _).trans hl
    have hpow : (one hw).val*a.val.val^l < 2^w := by
      change 1*a.val.val^l < 2^w
      rwa [one_mul,a.property]
    let rad := exactPower a hw l H hk
    have hrad : 0 < rad.val.val := by rw [rad.property]; exact Nat.pow_pos hb
    have he := GraphALU.pow_value a.val (one hw) l (by rw [a.property]; exact hb) hpow hk
    change (GraphALU.pow a.val (one hw) l).value = rad.val at he
    let data : Fin (alphabet * alphabet^l) := finCongr (pow_succ' alphabet l) t
    let z := divMod hw ⟨t.val,t.isLt.trans (h _ le_rfl)⟩ rad.val hrad
    let p : Fin alphabet × Fin (alphabet^l) := Grid.LogGraph.Run.split hw rad data (t.isLt.trans (h _ le_rfl))
    have hq : z.1.val = p.1.val := rfl
    have hr : z.2.val = p.2.val := rfl
    cases i using Fin.cases with
    | zero =>
      simp only [cellProgram,value_then,GraphALU.hold_value,he,GraphALU.div_value hw _ _ hrad]
      have hn : z.1.val < alphabet := by rw [hq]; exact p.1.isLt
      change (if h : z.1.val < alphabet then Program.done (some (⟨z.1.val,h⟩ : Fin alphabet))
        else Program.done none : Program w (Option (Fin alphabet))).value = some p.1
      rw [dif_pos hn]
      exact congrArg some (Fin.ext hq)
    | succ i =>
      simp only [cellProgram,value_then,GraphALU.hold_value,he,GraphALU.div_value hw _ _ hrad]
      have h' (j : ℕ) (hj : j ≤ l) := h j (hj.trans (Nat.le_succ _))
      have hz : z.2 = (⟨p.2.val,p.2.isLt.trans (h' _ le_rfl)⟩ : Word w) := Fin.ext hr
      change (cellProgram hw a l z.2 i.val).value = some (cellDigit hw a l hk h' p.2 i)
      rw [hz]
      exact ih hk h' p.2 i

theorem cellProgram_within {w alphabet : ℕ} (hw : 0 < w) (a : Exact w alphabet)
    (l : ℕ) (t : Word w) (i : ℕ) : Within (cellProgram hw a l t i) (10*w+1) := by
  induction l generalizing t i with
  | zero => exact widen (done_within _) (Nat.zero_le _)
  | succ l ih =>
    apply then_within
    · apply widen (GraphALU.hold_within [_,_] _ (GraphALU.pow_within _ _ _))
      simp
      omega
    · apply then_within
      · apply widen (GraphALU.hold_within [_] _ (GraphALU.div_within _ _))
        simp
        omega
      · cases i with
        | zero =>
          dsimp only
          split <;> exact Program.widen (done_within _) (Nat.zero_le _)
        | succ i => exact ih _ i

end Grid.WriterRun.Graph
