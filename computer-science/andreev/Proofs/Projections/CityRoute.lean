import CityWords

namespace Andreev.Direct

structure Route (d M : ℕ) where
  path : Fin M ↪ Position d
  step : ∀ i j : Fin M, j.val = i.val+1 →
    Shift (rotated d 0 (path j).val) (rotated d 0 (path i).val)

theorem route_exists {d M : ℕ} (size : M ≤ 2^d) : Nonempty (Route d M) := by
  obtain ⟨p,hp⟩ := tour_path size
  let e : Position d ≃ Bits d := Equiv.ofBijective (fun i => rotated d 0 i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨rotated_injective 0, by rw [bits_card, Fintype.card_fin]⟩)
  refine ⟨p.trans e.symm.toEmbedding, fun i j h => ?_⟩
  change Shift (e (e.symm (p j))) (e (e.symm (p i)))
  rw [e.apply_symm_apply,e.apply_symm_apply]
  exact hp i j h

#print axioms route_exists

end Andreev.Direct
