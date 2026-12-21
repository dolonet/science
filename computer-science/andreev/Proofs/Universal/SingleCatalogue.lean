import CostCatalogue
import UniversalCircuit
import SwitchRows

namespace Andreev.Cost

open Andreev.Bit Andreev.Network

/-- Turn the program prefix of a singleton-readable table into switches. -/
theorem prefix_catalogue {K : Type} [Field K] {k : ℕ}
    (b g : CircuitSize → ℕ) (B : ℕ)
    (circuit : ∀ s, RawCircuit (b s + s.val) (g s))
    (bits : ∀ i : ToProgram, Fin (b i.size) → Bool)
    (realizes : ∀ (i : ToProgram) (x : Fin i.size.val → Bool),
      (circuit i.size).accepted (Fin.append (bits i) x) ↔
        i.c.accepted (fun a => x (Fin.castLE i.inputs a)) ∧
          ∀ a : Fin i.size.val, i.n ≤ a.val → x a = false)
    (s : CircuitSize)
    (fixed : ∀ σ : Fin (b s) → Bool, ∃ m ≤ B*s.val,
      ∃ c : RawCircuit s.val m, ∀ x, c.accepted x ↔ (circuit s).accepted (Fin.append σ x))
    (w : ReadableTable K k (circuit s).accepted)
    (one : ∀ i a, (w.symbols i a).card = 1) :
    ∃ t : Catalogue K k s.val (b s) B, t.SingleData ∧ t.SingleSwitches := by
  let programRow := Fin.castAddEmb (n := b s) s.val
  let switch := programRow.trans w.address
  let t : Catalogue K k s.val (b s) B :=
    { pred := fun σ x => (circuit s).accepted (Fin.append σ x)
      read := w.programmed
      address := fun _ _ => rfl
      labels := fun _ _ => rfl
      switch := switch
      separate := by
        intro σ i j h
        have hval := congrArg Fin.val (w.address.injective h)
        change b s + i.val = j.val at hval
        exact (not_le_of_gt j.isLt) (hval ▸ Nat.le_add_right _ _)
      lists := fun j a => w.symbols (programRow j) a
      disjoint := fun j => w.disjoint (programRow j)
      control := by
        intro σ j y
        rw [w.programmed_matrix]
        constructor
        · intro h
          exact h.2 j rfl
        · intro hy
          refine ⟨(w.partition (programRow j) y).mpr ?_, ?_⟩
          · cases h : σ j
            · exact Or.inl (h ▸ hy)
            · exact Or.inr (h ▸ hy)
          · intro i hi
            have hij : j = i := switch.injective hi
            subst i
            exact hy
      fixed := by
        intro σ τ z hz
        funext y
        apply Bool.eq_iff_iff.mpr
        rw [w.programmed_matrix, w.programmed_matrix]
        constructor <;> intro h <;>
          exact ⟨h.1, fun j hj => (hz j hj.symm).elim⟩
      small := fixed
      realizes := by
        intro n g c hg hn
        let p : ToProgram := ⟨s, n, g, c, hg⟩
        exact ⟨bits p, realizes p⟩ }
  exact ⟨t, fun _ i a => one (Fin.natAdd (b s) i) a, fun j a => one (programRow j) a⟩

theorem single_catalogue {K : Type} [Field K] {k : ℕ} (u : UniversalFamily) (s : CircuitSize)
    (w : ReadableTable K k (u.circuit s).accepted)
    (one : ∀ i a, (w.symbols i a).card = 1) :
    ∃ t : Catalogue K k s.val (programCount s) u.linear, t.SingleData ∧ t.SingleSwitches := by
  exact prefix_catalogue programCount u.gates u.linear u.circuit ToProgram.bits u.realizes
    s (u.fixed s) w one

#print axioms Andreev.Cost.prefix_catalogue
#print axioms Andreev.Cost.single_catalogue

end Andreev.Cost
