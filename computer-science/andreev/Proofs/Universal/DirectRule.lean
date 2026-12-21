import PrivateTest

namespace Andreev.Bit

open DG29.TraceControls

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] [CharP F 2] [DecidableEq F] {m s d : ℕ}
  (e : BitFrame F m) (big : 2*s < 2^d) (space : d+12 ≤ m) (room : 22 * packSlots d + 5 ≤ m)
  (u : Compact.Tap s d → Bit) (pin : Fin s → Prop) (b : Fin s → Bit)

theorem direct_local_iff (f : PackPoint s d → F) :
    (∀ a, e.DirectRule big room u pin b a (f a) (e.reads (e.embed big space) f a)) ↔
      Compact.fits e big space room u f ∧ MatchesPins pin b (dataBits f) := by
  let w := e.reads (e.embed big space) f
  have check (j : Fin s) : w (.inr (.inr j)) = f (.inl j) :=
    e.reads_check (e.embed big space) (fun _ => rfl) f j
  have input (j : Fin s) : w (.inl j) = 0 := e.reads_input _ _ _
  have block (a : PackSite d) :
      Compact.controls (Compact.projected e room w + u) a =
        Compact.controls (Compact.probes e room s (w (blockPoint s d a)) + u) a :=
    (Compact.read_offset e room w a u).symm
  constructor
  · intro h
    have hc (j : Fin s) : f (.inr (.inr j)) = 0 ∧ (f (.inl j) = 0 ∨ f (.inl j) = 1) := by
      rw [← check j]
      exact h (.inr (.inr j))
    refine ⟨⟨⟨fun j => (hc j).2, fun a => (h (.inr (.inl a))).1, fun j => (hc j).1⟩,
      ?_⟩, ?_⟩
    · intro a
      rw [block a]
      exact (h (.inr (.inl a))).2
    · intro j
      exact (e.private_test (by omega) _ _ _ _ (input j) (hc j).2).mp (h (.inl j))
  · rintro ⟨⟨⟨bits, records, zero⟩, sites⟩, hpins⟩ (j | a | j)
    · exact (e.private_test (by omega) _ _ _ _ (input j) (bits j)).mpr (hpins j)
    · have h := sites a
      rw [block a] at h
      exact ⟨records a,h⟩
    · refine ⟨zero j, ?_⟩
      change w (.inr (.inr j)) = 0 ∨ w (.inr (.inr j)) = 1
      rw [check j]
      exact bits j

theorem direct_equiv :
    ∃ g : {f : PackPoint s d → F //
          ∀ a, e.DirectRule big room u pin b a (f a) (e.reads (e.embed big space) f a)} ≃
        {x // ((Compact.controls u).program s).accepts big x ∧ MatchesPins pin b x},
      (∀ f, (g f).val = dataBits f.val) ∧
      (∀ x, (g.symm x).val = e.packArray x.val (runRecords (Compact.controls u) x.val)) := by
  obtain ⟨p, read, inv⟩ := Compact.bijection e big space room u
  let both := fun f => e.direct_local_iff big space room u pin b f
  let g : {f : PackPoint s d → F //
          ∀ a, e.DirectRule big room u pin b a (f a) (e.reads (e.embed big space) f a)} ≃
        {x // ((Compact.controls u).program s).accepts big x ∧ MatchesPins pin b x} :=
    { toFun := fun f => ⟨dataBits f.val,
        ((Compact.fits_iff e big space room u f.val).mp ((both _).mp f.property).1).2,
        ((both _).mp f.property).2⟩
      invFun := fun x => ⟨(p.symm ⟨x.val,x.property.1⟩).val, (both _).mpr
        ⟨(p.symm ⟨x.val,x.property.1⟩).property, by
          rw [← read, p.apply_symm_apply]
          exact x.property.2⟩⟩
      left_inv := by
        intro f
        apply Subtype.ext
        rw [inv]
        exact ((Compact.fits_iff e big space room u f.val).mp ((both _).mp f.property).1).1
      right_inv := by
        intro x
        apply Subtype.ext
        change dataBits (p.symm ⟨x.val,x.property.1⟩).val = x.val
        rw [← read, p.apply_symm_apply] }
  exact ⟨g, fun _ => rfl, fun x => inv ⟨x.val,x.property.1⟩⟩

end BitFrame

#print axioms BitFrame.direct_local_iff
#print axioms BitFrame.direct_equiv

end Andreev.Bit
