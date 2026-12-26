import Grid.RectReaderFrame

/-! Relate the recognized bit language to the precise promised
BookTape inputs used by the recognition programs. The geometric
objects in this theorem are never manufactured by the checker. -/
namespace Grid.RectReader
open Finset ScanDigits Scan BookTape Physical SuccinctCost

def Formed (allow : ℕ → ℕ → Bool) (bits : List Bool) : Prop :=
  ∃ (d B : ℕ) (n : Point d) (l : List (Raw (Fin d) B))
    (D : Tape (screen n) l) (F : Book D),
    0 < d ∧ (∀ i, 1 ≤ n i) ∧ bits = bookTape F ∧
      ∀ t ∈ l, allow t.pos.length t.neg.length = true

theorem formed_of_presentation {allow : ℕ → ℕ → Bool} (P : Presentation allow) : Formed allow P.bits := by
  obtain ⟨d,B,m,n,p,rs,hd,hdb,hn,hc,hm,ht,hr,hp,hi,hf⟩ := P
  dsimp only [Presentation.bits] at *
  subst m
  let l : List (Raw (Fin d) B) := rs.attach.map fun z =>
    ⟨z.val.1.map p,z.val.2.map p,by simpa using (hr z.val z.property).1,
      by simpa using (hr z.val z.property).2.1⟩
  have hl : l.length = rs.length := by simp [l]
  let D : Tape (screen n) l :=
    { listing := ⟨by simpa using hdb,hm,hl.symm ▸ ht,by
        intro t ht
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
        constructor
        · intro x hx
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
          exact hp j
        · intro x hx
          obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
          exact hp j⟩
      cell := fun j => ⟨p j,hp j⟩
      complete := ⟨fun _ _ h => hi (congrArg Subtype.val h),by
        rintro ⟨x,hx⟩
        obtain ⟨j,hj⟩ := hf x hx
        exact ⟨j,Subtype.ext hj⟩⟩ }
  let F : Book D :=
    { row := fun i s => BookTape.selected (rs.get (i.cast hl)) s
      correct := by
        intro i s
        cases s <;> simp only [BookTape.selected,projected,l,List.get_map,List.get_attach] <;> rfl }
  have hrows : bookRows F = rs := by
    apply List.ext_get
    · rw [bookRows_length,hl]
    · intro i h₁ h₂
      have H := bookRows_at F (⟨i,by simpa only [bookRows_length] using h₁⟩ : Fin l.length)
      simpa only [F,BookTape.selected] using H
  refine ⟨d,B,n,l,D,F,hd,hn,?_,?_⟩
  · change tape B _ p rs = bookTape F
    rw [bookTape,hrows]
    rfl
  · intro t ht
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
    simpa only [List.length_map] using (hr z.val z.property).2.2

theorem presentation_of_formed {allow : ℕ → ℕ → Bool} {bits : List Bool}
    (h : Formed allow bits) : ∃ P : Presentation allow, bits = P.bits := by
  obtain ⟨d,B,n,l,D,F,hd,hn,rfl,ha⟩ := h
  let P : Presentation allow :=
    { dimension := d
      bound := B
      cells := (screen n).card
      sides := n
      points := coords D
      rows := bookRows F
      positiveDimension := hd
      dimensionBound := by simpa using D.listing.dim
      positiveSides := hn
      card_eq := rfl
      cellBound := D.listing.cells
      termBound := by simpa only [bookRows_length] using D.listing.terms
      rowSpec := by
        intro a ha'
        obtain ⟨i,rfl⟩ := (List.mem_ofFn _ _).mp ha'
        have hp := F.correct i .pos
        have hq := F.correct i .neg
        simp only [projected] at hp hq
        have hph := congrArg List.length hp
        have hqh := congrArg List.length hq
        simp only [List.length_map] at hph hqh
        exact ⟨F.length i .pos,F.length i .neg,by rw [hph,hqh]; exact ha _ (List.get_mem ..)⟩
      contained := fun j => (D.cell j).property
      distinct := fun _ _ h => D.complete.1 (Subtype.ext h)
      covers := by
        intro x hx
        obtain ⟨j,hj⟩ := D.complete.2 ⟨x,hx⟩
        exact ⟨j,congrArg Subtype.val hj⟩ }
  exact ⟨P,rfl⟩

theorem exact_port (allow : ℕ → ℕ → Bool) (bits : List Bool) :
    valid allow bits = true ↔ Formed allow bits := by
  rw [valid_exact]
  constructor
  · rintro ⟨P,rfl⟩
    exact formed_of_presentation P
  · exact presentation_of_formed

def anyWidth (_ _ : ℕ) : Bool := true

def widthAtMost (w p q : ℕ) : Bool := decide (p+q ≤ w)

def signsAtMost (p q a b : ℕ) : Bool := decide (a ≤ p ∧ b ≤ q)

end Grid.RectReader
