import Grid.LPathSweep

/-! The descending order of calls matters for the witness. The loop
invariant includes the complete suffix, even if a packet was short. -/
namespace Grid.LPath
open Closed Closed.Register LBank
open Grid.Register (Expr Procedure)
open Grid.Register.RSpace
open BudgetRun
open Scan (Engine)
variable {r b : ℕ}
open Physical (ReaderStep combine)
variable {v u t : File r} {x y z tail : Stream} {e : Env b}

open Closed.Macro
open Scan (Fold)

theorem sweep_trace {c : Prog r} {p : Procedure .path} {A : ℕ → ℕ}
    (se : Safe e) (hc : Tracks p (extended e) A c)
    {s : Grid.Register.Store} {w m : ℕ} (hs : SmallAll s m) (hw : 0 < w)
    (hb : b+1 < r) (f : Fold) (d : Expr) (ha : A (allowance d m) < 2^w)
    (j : ℕ) (hj : j ≤ d.eval s) (v : File r) (hv : Fits v w) (he : Holds e s v)
    (a : Bool) (ho : v (reg b) = a.toNat) (hn : v (reg (b+1)) = j)
    (x : Stream) (hx : x.length ≤ v (budget r)) (ht : tail = [] ∨ x.length = v (budget r)) :
    let ans := part p s f j hj x
    ∃ u : File r, Fits u w ∧ Effects b v u x ans.2 ∧
      u (reg b) = (combine (ReaderStep.every f) a ans.1).toNat ∧
      Choice.Eval (sweep f b c) (looking (reg (b+1)) (.start s.input) w v) (x ++ tail)
        (looking (reg (b+1)) (.start s.input) w u) (ans.2 ++ tail) := by
  induction j generalizing v a x with
  | zero =>
    refine ⟨v,hv,⟨fun _ _ _ => rfl,?_⟩,?_,.stop ?_⟩
    · simp [part,ReaderStep.loop,ReaderStep.bit]
    · simpa only [part,ReaderStep.loop,ReaderStep.bit,unit] using ho
    · rw [hasMore_eq _ _ _ _ hv,hn]; decide
  | succ j ih =>
    have hroom := se.room
    let i := reg (r:=r) (b+1)
    let z := Function.update v i (v i-1)
    have hz : Fits z w := updates_fit hv _ _ ((Nat.sub_le ..).trans_lt (hv _))
    have sz : Same (b+1) v z := Same.write _ hb le_rfl _
    have hjz : z i = j := by simp [z,i,hn]
    have hez := he.same (sz.down (by omega))
    have hbud : z (budget r) = v (budget r) := sz 1 (by omega)
    rw [← hbud] at hx ht
    obtain ⟨t,htt,st,ot,et⟩ := hc (s.push j) _ w z x tail (hs.push d hj) ha hz
      (holds_extended s hez hjz) hx ht
    let y := p.eval (s.push j) x
    have h₀ : t (reg b) = a.toNat :=
      (st.1 b (by omega) hroom.ne').trans ((sz b (by omega)).trans ho)
    have h₁ : t i = j := (st.1 (b+1) (by omega) (by omega)).trans hjz
    let zbit := combine (ReaderStep.every f) a y.1
    let u := Function.update t (reg b) zbit.toNat
    have hu : Fits u w := updates_fit htt _ _ ((flag_lt_two zbit).trans_le (below_pow w hw))
    have su : Same b t u := Same.write _ (by omega) le_rfl _
    have hj' : u i = j := by
      have hne : i ≠ reg b := reg_ne hb (by omega) (by omega)
      simp [u,hne,h₁]
    have se' := ((st.down (by omega : b ≤ b+2)).before (sz.down (by omega)) hroom).after su hroom
    obtain ⟨hy,ht'⟩ := se'.next (hbud ▸ hx) (hbud ▸ ht) suffix_length
    obtain ⟨g,hg,sg,og,eg⟩ := ih (Nat.le_of_succ_le hj) u hu (se'.1.holds se he)
      zbit (by simp [u]) hj' y.2 hy ht'
    have hz' : (part p s f j (Nat.le_of_succ_le hj) y.2).2.length ≤ y.2.length := by
      obtain ⟨d',hd⟩ := eg.suffix
      have H := congrArg List.length hd
      simp only [List.length_append] at H
      omega
    refine ⟨g,hg,se'.trans sg suffix_length hz',?_,.again ?_ ?_ eg⟩
    · dsimp only [zbit] at og
      rw [assoc] at og
      exact og
    · rw [hasMore_eq _ _ _ _ hv,hn]; simp
    · exact .seq (.det (Closed.Macro.restore_eval (bank_AtWord ..)))
        (.seq (.det (dec_changes _ _ v hv i)) (.seq et
          (.seq (.det (merge_spec _ (ReaderStep.every f) hw h₀ ot))
            (.det (focus_eval (bank_AtWord ..))))))

end Grid.LPath
