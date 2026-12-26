import Grid.StaticMemoryService

/-! A nested consultation starts on the actual unread witness suffix.
The retained head index and the length of the local input are bounded
by the original certificate, including on early exits. -/
namespace Grid.Physical.Static.Memory
open Scan Direct Run Charge Succinct SuccinctCost SignedHorn
open Dispatch (Mark Stack Machine)
variable {a b d B m t : ℕ}

theorem leaf_suffix (A : Input B d m t) (v : List Bool) (e : Engine) (k : ℕ)
    (u : Env a b m t) (r : Stack B) (s : List Bool) (p : Script a b) :
    ∃ j, (perform A v (service A e k) u r s p).value.2 = s.drop j := by
  cases p with
  | consult st fam =>
    exact ⟨callWitnessBits m e,localCall_suffix (reply A u.asSub st fam) e s⟩
  | refs z l p =>
    refine ⟨0,?_⟩
    rw [perform,enterRead_value]
    rfl
  | narrow u k =>
    refine ⟨0,?_⟩
    rw [perform,enterRead_value]
    rfl
  | equal x y =>
    refine ⟨0,?_⟩
    rw [perform]
    rfl
  | _ => exact ⟨0,rfl⟩

theorem tick_suffix (A : Input B d m t) (v : List Bool) (e : Engine) (k : ℕ)
    (q : Focus m t) (s : Machine B) :
    ∃ j, (meterStep A v (service A e k) q s).value.2 = s.2.drop j := by
  rcases s with ⟨r|⟨r,x⟩,s⟩
  · simp only [meterStep]
    cases (locateRead A q r).value with
    | none => exact ⟨0,rfl⟩
    | some p => exact leaf_suffix A v e k p.env r s p.script
  · exact ⟨0,rfl⟩

theorem count_suffix (A : Input B d m t) (v : List Bool) (e : Engine) (k : ℕ)
    (q : Focus m t) (i : ℕ) (s : Machine B) (n : ℕ) :
    ∃ j, (count A v (service A e k) q i s n).value.2 = s.2.drop j := by
  induction i generalizing s n with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    rw [count]
    split
    · exact ⟨0,rfl⟩
    obtain ⟨j,hj⟩ := tick_suffix A v e k q s
    obtain ⟨r,hr⟩ := ih (meterStep A v (service A e k) q s).value
      (n+(meterStep A v (service A e k) q s).reads)
    exact ⟨r+j,hr.trans (by rw [hj,List.drop_drop])⟩

theorem outer_suffix (A : Input B d m t) (P : File) (w : List Bool) (i : ℕ) :
    ∃ j, (prefixCost A P w i).value.2 = w.drop j := count_suffix ..

theorem outer_suffix_length (A : Input B d m t) (P : File) (w : List Bool) (i : ℕ) :
    (prefixCost A P w i).value.2.length ≤ w.length := by
  obtain ⟨j,hj⟩ := outer_suffix A P w i
  rw [hj,List.length_drop]
  exact Nat.sub_le _ _

end Grid.Physical.Static.Memory
