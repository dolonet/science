import CopyMap

namespace Andreev.Network

open DG285.Sign

variable {V E I B T : Type} {H : Graph V E I} {u v : T → B}

theorem CopyMap.connected (M : CopyMap H u v) (y : B) :
    Relation.ReflTransGen (Adjacent u v) (u (M.place H.anchor)) y := by
  let base := u (M.place H.anchor)
  let P (x : B) := Relation.ReflTransGen (Adjacent u v) base x
  have move (t : T) : P (u t) ↔ P (v t) :=
    ⟨fun h => h.tail ⟨t, Or.inl ⟨rfl,rfl⟩⟩, fun h => h.tail ⟨t, Or.inr ⟨rfl,rfl⟩⟩⟩
  have copy := M.propagate P (fun t _ => move t)
  let Q (z : V) := ∀ x, M.owner x = z → P x
  have same (x : B) : Q (M.owner x) ↔ P x :=
    ⟨fun h => h x rfl, fun h z hz => copy x z hz.symm h⟩
  have along (e : E) : Q (H.src e) ↔ Q (H.dst e) := by
    have hh := (same _).trans ((move (M.place e)).trans (same _).symm)
    rcases M.ends e with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · rwa [hl, hr] at hh
    · rw [hl, hr] at hh
      exact hh.symm
  have start : Q (H.src H.anchor) := by
    have h := (same base).mpr Relation.ReflTransGen.refl
    change Q (M.owner (u (M.place H.anchor))) at h
    rcases M.ends H.anchor with ⟨hl,_⟩ | ⟨hl,_⟩
    · rwa [hl] at h
    · apply (along H.anchor).mpr
      rwa [hl] at h
  have every (z : V) : Q z := by
    induction H.connected z with
    | refl => exact start
    | tail _ h ih =>
      rcases h with ⟨e, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact (along e).mp ih
      · exact (along e).mpr ih
  exact every _ y rfl

#print axioms CopyMap.connected

end Andreev.Network
