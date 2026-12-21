import Tours

namespace Andreev.Cuts

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Orders (root : V) :=
  {e : Fin (Fintype.card V) ≃ V // ∀ i : Fin (Fintype.card V), i.val = 0 → e i = root}

private noncomputable def initial (root : V) : Orders root := by
  letI : Nonempty V := ⟨root⟩
  let z : Fin (Fintype.card V) := ⟨0,Fintype.card_pos⟩
  let e := (Fintype.equivFin V).symm
  refine ⟨e.trans (Equiv.swap (e z) root),?_⟩
  intro i hi
  rw [show i = z from Fin.ext hi]
  exact Equiv.swap_apply_left _ _

noncomputable def rootedOrders (root : V) : Equiv.Perm {x // x ≠ root} ≃ Orders root := by
  letI : Nonempty V := ⟨root⟩
  let z : Fin (Fintype.card V) := ⟨0,Fintype.card_pos⟩
  let e := initial root
  let f (p : Equiv.Perm {x // x ≠ root}) : Orders root :=
    ⟨e.val.trans (Equiv.Perm.ofSubtype p),fun i hi => by
      rw [Equiv.trans_apply,e.property i hi]
      exact Equiv.Perm.ofSubtype_apply_of_not_mem p (not_not.mpr rfl)⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro p r h
    apply Equiv.ext
    intro x
    have eq := congrArg (fun a : Orders root => a.val (e.val.symm x.val)) h
    simp only [f, Equiv.trans_apply, Equiv.apply_symm_apply,
      Equiv.Perm.ofSubtype_apply_of_mem (p := fun v => v ≠ root) (a := x.val) _ x.property] at eq
    exact Subtype.ext eq
  · intro a
    let u : Equiv.Perm V := e.val.symm.trans a.val
    have fixed : u root = root := by
      have ez : e.val.symm root = z := e.val.symm_apply_eq.mpr (e.property z rfl).symm
      exact (congrArg a.val ez).trans (a.property z rfl)
    have iff (x : V) : x ≠ root ↔ u x ≠ root := by
      rw [← fixed, u.injective.ne_iff, fixed]
    refine ⟨u.subtypePerm iff, Subtype.ext (Equiv.ext fun i => ?_)⟩
    change Equiv.Perm.ofSubtype (u.subtypePerm iff) (e.val i) = a.val i
    by_cases h : e.val i ≠ root
    · rw [Equiv.Perm.ofSubtype_apply_of_mem (p := fun v => v ≠ root) (a := e.val i) _ h]
      change u (e.val i) = a.val i
      simp only [u, Equiv.trans_apply, Equiv.symm_apply_apply]
    · have eq := e.val.injective ((not_not.mp h).trans (e.property z rfl).symm)
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun v => v ≠ root) (a := e.val i) _ h,eq,e.property z rfl,a.property z rfl]

theorem orders_card (root : V) :
    Fintype.card (Orders root) = (Fintype.card V - 1).factorial := by
  rw [← Fintype.card_congr (rootedOrders root), Fintype.card_perm,
    Fintype.card_subtype_compl (fun x => x = root), Fintype.card_subtype_eq]

#print axioms rootedOrders
#print axioms orders_card

end Andreev.Cuts
