import Grid.BookTapeRead

/-! Movement accounting for the cursor that traverses the framed input.
A successful access visits the prefix up to the field, then a caller
can rewind by the returned distance. -/
namespace Grid.BookTape
open Grid.ScanDigits
open Grid.Scan (Side)

def span (M : ℕ) (c : Cursor) : Prop := c.position + c.unread.length = M

theorem skip_span {M : ℕ} {c : Cursor} (hc : span M c) (j : ℕ) :
    span M (c.skip j) := by
  unfold span at hc ⊢
  rw [(Cursor.skip_spec _ _).1, (Cursor.skip_spec _ _).2, List.length_drop]
  by_cases h : j ≤ c.unread.length
  · rw [Nat.min_eq_left h]
    omega
  · rw [Nat.min_eq_right (by omega)]
    omega

theorem read_span {M : ℕ} {c : Cursor} (hc : span M c) (w x : ℕ) :
    span M (c.read w x).2 := by
  rw [(Cursor.read_spec _ _ _).2]
  exact skip_span hc w

theorem takeTag_span {M : ℕ} {c t : Cursor} {tag : Bool} (hc : span M c)
    (h : takeTag c tag = some t) : span M t := by
  unfold takeTag at h
  split at h
  · cases h
    exact skip_span hc _
  · contradiction

theorem openSide_span {M w n : ℕ} {c t : Cursor} {tag : Bool} (hc : span M c)
    (h : openSide w tag c = some (n,t)) : span M t := by
  unfold openSide at h
  obtain ⟨afterTag, h₁, h₂⟩ := Option.map_eq_some.mp h
  have he : (afterTag.read w 0).2 = t := congrArg Prod.snd h₂
  rw [← he]
  exact read_span (takeTag_span hc h₁) ..

theorem skipSide_span {M w : ℕ} {c t : Cursor} {tag : Bool} (hc : span M c)
    (h : skipSide w tag c = some t) : span M t := by
  obtain ⟨⟨n,afterHeader⟩, h₁, h₂⟩ := Option.map_eq_some.mp h
  change afterHeader.skip (n*w) = t at h₂
  rw [← h₂]
  exact skip_span (openSide_span hc h₁) _

theorem skipRow_span {M w : ℕ} {c t : Cursor} (hc : span M c)
    (h : skipRow w c = some t) : span M t := by
  change ((takeTag c true).bind (fun c => (skipSide w false c).bind (skipSide w true))) = some t at h
  obtain ⟨c₁, h₁, h⟩ := Option.bind_eq_some.mp h
  obtain ⟨c₂, h₂, h₃⟩ := Option.bind_eq_some.mp h
  exact skipSide_span (skipSide_span (takeTag_span hc h₁) h₂) h₃

theorem seekRow_span {M w : ℕ} {c t : Cursor} (hc : span M c) (j : ℕ)
    (h : seekRow w j c = some t) : span M t := by
  induction j generalizing c with
  | zero =>
    simp [seekRow] at h
    rwa [← h]
  | succ j ih =>
    cases he : skipRow w c with
    | none => simp [seekRow, he] at h
    | some v => exact ih (skipRow_span hc he) (by simpa [seekRow, he] using h)

theorem openRowSide_span {M w n : ℕ} {c t : Cursor} (hc : span M c) (s : Side)
    (h : openRowSide w s c = some (n,t)) : span M t := by
  cases s with
  | pos =>
    change (takeTag c true).bind (openSide w false) = some (n,t) at h
    obtain ⟨v,hv,ht⟩ := Option.bind_eq_some.mp h
    exact openSide_span (takeTag_span hc hv) ht
  | neg =>
    change (takeTag c true).bind (fun v => (skipSide w false v).bind (openSide w true)) =
      some (n,t) at h
    obtain ⟨v,hv,ht⟩ := Option.bind_eq_some.mp h
    obtain ⟨u,hu,ht⟩ := Option.bind_eq_some.mp ht
    exact openSide_span (skipSide_span (takeTag_span hc hv) hu) ht

theorem layout_span {d m : ℕ} (B N : ℕ) (ps : Fin m → Point d) (rows : List (RawRow m)) :
    span (tape B N ps rows).length (readLayout (tape B N ps rows)).2 := by
  rw [readLayout_spec]
  simp [span, tape, List.length_append, Nat.add_assoc]

theorem readAt_bounded {M : ℕ} {c : Cursor} (hc : span M c) (off w : ℕ) :
    (readAt c off w).forward ≤ M := by
  have H := read_span (skip_span hc off) w 0
  unfold span at H
  exact (Nat.le_add_right ..).trans_eq H

theorem readCell_bounded {bits : List Bool} (h : span bits.length (readLayout bits).2)
    {r i : ℕ} {out : Access} (ho : readCell bits r i = some out) :
    out.forward ≤ bits.length := by
  cases he : readLayout bits with
  | mk meta c =>
    rw [he] at h
    simp only [readCell, he] at ho
    split at ho
    · cases ho
      exact readAt_bounded h ..
    · contradiction

theorem openSign_span {bits : List Bool} (hr : span bits.length (readLayout bits).2)
    {i n w : ℕ} {s : Side} {out : Cursor} (h : openSign bits i s = some (n,w,out)) :
    span bits.length out := by
  cases he : readLayout bits with
  | mk meta c =>
    rw [he] at hr
    simp only [openSign, he] at h
    split at h
    · obtain ⟨v,hv,h'⟩ := Option.bind_eq_some.mp h
      obtain ⟨⟨nv,t⟩,ht,h''⟩ := Option.map_eq_some.mp h'
      have hs := seekRow_span (skip_span hr _) _ hv
      have hh := openRowSide_span hs _ ht
      cases h''
      exact hh
    · contradiction

theorem readLength_bounded {bits : List Bool} (hr : span bits.length (readLayout bits).2)
    {i : ℕ} {s : Side} {out : Access} (h : readSignLength bits i s = some out) :
    out.forward ≤ bits.length := by
  obtain ⟨⟨n,w,c⟩, hc, h⟩ := Option.map_eq_some.mp h
  rw [← h]
  exact (Nat.le_add_right ..).trans_eq (openSign_span hr hc)

theorem readRef_bounded {bits : List Bool} (hr : span bits.length (readLayout bits).2)
    {i j : ℕ} {s : Side} {out : Access} (h : readRef bits i s j = some out) :
    out.forward ≤ bits.length := by
  obtain ⟨⟨n,w,c⟩, hc, h⟩ := Option.bind_eq_some.mp h
  dsimp only at h
  split at h
  · cases h
    exact readAt_bounded (openSign_span hr hc) ..
  · contradiction

end Grid.BookTape
