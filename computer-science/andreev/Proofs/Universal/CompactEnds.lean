import CompactPanel

namespace Andreev.Bit.Compact

variable {s d v : ℕ}

noncomputable def tip (vt : v < 2^(d-0)) : Fin (2^d) :=
  blockEquiv (Nat.zero_le d) (⟨v,vt⟩,0)

theorem panel_leaf (big : 2*s < 2^d) (p : Program s d) (vt : v < 2^(d-0))
    (i : Fin (portWidth 0)) :
    (panel p).code (atLane (Nat.zero_le d) vt i) false =
      let dig (k : Fin (swapLeafWidth i)) :=
        p (.inr (.inr (.inl (tip vt,leafKey k))))
      readCode (swapLeafDigit dig false) (swapLeafDigit dig true) := by
  let a := atLane (Nat.zero_le d) vt i
  have zero : i.val/4 = 0 := Nat.div_eq_of_lt i.isLt
  have pin : a.place.2 = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have leaf : a.place.1.val * 64 + a.cell.2.val = d := by
    change (d-0)/64*64+(d-0)%64=d
    omega
  have tags (k : Fin (swapLeafWidth i)) :
      fill p a.cell (.inr (.inr (.inl (a.place.1,(leafKey k).castSucc)))) =
        p (.inr (.inr (.inl (tip vt,leafKey k)))) := by
    have eq := fill_at big p (.inr (.inr (.inl (tip vt,leafKey k))))
    have same : a.cell = site (tip vt) d := by
      simp only [a,Lane.cell,atLane,zero,site]
      rfl
    rw [same]
    exact eq
  change (panel p).code a false = _
  rw [panel_code,control,if_pos leaf,pin]
  unfold leafCode
  dsimp only
  rw [funext tags]

theorem panel_gate (big : 2*s < 2^d) (p : Program s d)
    (i : Fin (s+1)) (x y : Bool) :
    ((panel p).program s).op (s+i.val) x y =
      p (.inr (.inr (.inr (.inl (i,x,y))))) :=
  fill_at big p (.inr (.inr (.inr (.inl (i,x,y)))))

theorem panel_pad (big : 2*s < 2^d) (p : Program s d) (i : Fin s) :
    ((panel p).program s).pad i =
      p (.inr (.inr (.inr (.inr (i,false))))) :=
  fill_at big p (.inr (.inr (.inr (.inr (i,false)))))

theorem panel_flip (big : 2*s < 2^d) (p : Program s d) (i : Fin s) :
    ((panel p).program s).flip i =
      p (.inr (.inr (.inr (.inr (i,true))))) :=
  fill_at big p (.inr (.inr (.inr (.inr (i,true)))))

theorem panel_tail (big : 2*s < 2^d) (p : Program s d) {r : ℕ}
    (gt : 2*s < r) (lt : r < 2^d) (x y : Bool) :
    ((panel p).program s).op r x y = false := by
  have off (i : ℕ) (hi : i ≤ 2*s) : rootSite d i ≠ rootSite d r := by
    intro eq
    have inj := @rootSite_injective d ⟨i,by omega⟩ ⟨r,lt⟩ eq
    have : i = r := congrArg (fun z : Fin (2^d) => z.val) inj
    omega
  change fill p (rootSite d r) (.inr (.inr (.inr (x,y)))) = false
  apply Bool.eq_false_iff.mpr
  rw [fill, Ne, truthBit_iff]
  rintro ⟨(⟨⟨j,w⟩,k⟩|⟨⟨j,w⟩,b,r,t⟩|⟨w,k⟩|⟨i,a,b⟩|⟨i,(_|_)⟩),eq,_⟩ <;>
    simp [dest] at eq
  · exact off _ (by have := i.isLt; omega) eq.1
  · exact off _ (by have := i.isLt; omega) eq.1

#print axioms panel_leaf
#print axioms panel_gate
#print axioms panel_pad
#print axioms panel_flip
#print axioms panel_tail

end Andreev.Bit.Compact
