import Grid.LBankUnary

/-! A condition means exactly one, also when the scalar can exceed one. -/
namespace Grid.LBank
open Closed Code Closed.Register Closed.Macro
open Grid.Register (Expr Op)
open Grid.Register.RSpace (Small allowance need depth allowance_base)
variable {r b : ℕ}

def ifOne (i : Fin r) (p q : Code r) : Code r :=
  ifZero i q (decrement i ≫ₛ ifZero i p q)

theorem built_branch {p q l : Expr} (hp : Built p) (hq : Built q) (hl : Built l) :
    Built (.branch p q l) := by
  intro r b e hr
  simp only [space,depth] at hr
  have hb : b < r := by omega
  obtain ⟨a,ha⟩ := hp (r:=r) e (by unfold space; omega)
  obtain ⟨c,hc⟩ := hq (r:=r) e (by unfold space; omega)
  obtain ⟨d,hd⟩ := hl (r:=r) e (by unfold space; omega)
  refine ⟨a ≫ₛ ifOne (reg b) c d,fun s m w v hs h hv he => ?_⟩
  simp only [allowance] at h
  simp only [need] at hs
  obtain ⟨z,hz,sz,oz,ez⟩ := ha s m w v (hs.slots (by omega)) (by omega) hv he
  simp only [Expr.eval,← oz]
  by_cases ho : z (reg b) = 0
  · obtain ⟨u,hu,su,ou,eu⟩ := hd s m w z (hs.slots (by omega)) (by omega) hz (he.same sz)
    refine ⟨u,hu,sz.trans su,by simpa [ho] using ou,ez.seq ?_⟩
    exact ifZero_changes _ _ z hz _ _ _ (by rw [if_pos ho]; exact eu)
  · let t := Function.update z (reg b) (z (reg b)-1)
    have ht : Fits t w := updates_fit hz _ _ ((Nat.sub_le ..).trans_lt (hz _))
    have st := sz.trans (Same.write z hb le_rfl (z (reg b)-1))
    have h' : t (reg b) = 0 ↔ z (reg b) = 1 := by simp [t]; omega
    have H : Writes (if t (reg b) = 0 then c else d) (Tape.start s.input) w b t
        (if z (reg b) = 1 then q.eval s else l.eval s) := by
      simp only [h']
      split
      · exact hc s m w t (hs.slots (by omega)) (by omega) ht (he.same st)
      · exact hd s m w t (hs.slots (by omega)) (by omega) ht (he.same st)
    obtain ⟨u,hu,su,ou,eu⟩ := H
    refine ⟨u,hu,st.trans su,ou,ez.seq ?_⟩
    apply ifZero_changes _ _ z hz
    rw [if_neg ho]
    exact (dec_changes _ _ z hz _).seq (ifZero_changes _ _ t ht _ _ _ eu)

end Grid.LBank
