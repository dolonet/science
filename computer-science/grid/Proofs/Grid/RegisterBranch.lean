import Grid.RegisterLoop

/-! Conditional implementations can be justified on disjoint families
of stores. Only the selected branch is evaluated at run time. -/
namespace Grid.Register
variable {ι κ : Type}

variable {C : Context ι} {f : ι → ℕ} {c p : ι → Bool}

theorem Test.split (hc : Test C c)
    (ht : Have (C ∘ Subtype.val) (fun i : {i // c i = true} => f i.1))
    (hf : Have (C ∘ Subtype.val) (fun i : {i // c i = false} => f i.1)) : Have C f := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := ht
  obtain ⟨d,hd⟩ := hf
  refine ⟨.branch a b d,fun i => ?_⟩
  simp only [Expr.eval,ha]
  cases h : c i with
  | false => exact hd ⟨i,h⟩
  | true => exact hb ⟨i,h⟩

theorem Test.cases (hc : Test C c)
    (ht : Test (C ∘ Subtype.val) (fun i : {i // c i = true} => p i.1))
    (hf : Test (C ∘ Subtype.val) (fun i : {i // c i = false} => p i.1)) : Test C p :=
  hc.split ht.nat hf.nat

end Grid.Register
