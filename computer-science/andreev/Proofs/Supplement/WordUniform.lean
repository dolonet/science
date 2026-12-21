import WordStream

namespace Andreev.Bit

open Turing Computability Function

private theorem run_unique (m : FinTM2) {xs : List (m.Γ m.k₀)}
    {ys zs : List (m.Γ m.k₁)} {u v : ℕ}
    (a : TM2OutputsInTime m xs (some ys) u)
    (b : TM2OutputsInTime m xs (some zs) v) (hle : a.steps ≤ b.steps) :
    ys = zs := by
  let f : Option m.Cfg → Option m.Cfg := flip bind m.step
  have ha : f^[a.steps] (some (initList m xs)) = some (haltList m ys) := a.evals_in_steps
  have hb : f^[b.steps] (some (initList m xs)) = some (haltList m zs) := b.evals_in_steps
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, Nat.add_comm, iterate_add_apply, ha] at hb
  cases d with
  | zero =>
    have hh := congrArg (fun c : m.Cfg => c.stk m.k₁) (Option.some.inj hb)
    simpa [haltList] using hh
  | succ d =>
    have fixed : f^[d] none = none := by
      clear hb hd
      induction d with
      | zero => rfl
      | succ d ih => rw [iterate_succ_apply]; exact ih
    rw [iterate_succ_apply] at hb
    change f^[d] none = some (haltList m zs) at hb
    rw [fixed] at hb
    cases hb

/-- Coincident inputs force coincident outputs, even if the promises
are indexed by different data. -/
theorem WordTime.functional {I : Type*} {A B : Type} {x : I → List A} {y : I → List B}
    (h : WordTime x y) {s t : I} (e : x s = x t) : y s = y t := by
  obtain ⟨m,_,i,o,p,r⟩ := h
  obtain ⟨a⟩ := (r s).2
  obtain ⟨b⟩ := (r t).2
  rw [e] at a
  apply List.reverse_injective
  apply List.map_injective_iff.mpr o.injective
  rcases le_total a.steps b.steps with ab | ba
  · exact run_unique m a b ab
  · exact (run_unique m b a ba).symm

/-- For total functions on fixed encodings, remove the output reversal
and recover the polynomial time predicate of mathlib. -/
theorem WordTime.computable {α β : Type} (ea : FinEncoding α) (eb : FinEncoding β)
    (f : α → β) (h : WordTime ea.encode (fun t => eb.encode (f t))) :
    Nonempty (TM2ComputableInPolyTime ea eb f) := by
  letI := eb.ΓFin
  obtain ⟨m,_,i,o,p,r⟩ := h.trans (WordTime.reverse _)
  refine ⟨⟨⟨m,i.symm,o.symm⟩,p,fun t => ?_⟩⟩
  have := (r t).2
  simp only [List.reverse_reverse] at this
  exact Classical.choice this

#print axioms WordTime.functional
#print axioms WordTime.computable

end Andreev.Bit
