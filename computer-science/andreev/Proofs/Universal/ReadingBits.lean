import TraceControls

namespace Andreev.Two

open DG29.TraceControls

variable (X Y D : Type) {F : Type} [Field F] [Algebra Bit F] {m : ℕ}
  (coord : F ≃ₗ[Bit] (Fin m → Bit))

/-- The binary coordinates of the first readings, auxiliary checks, and data readings. -/
noncomputable def readingBits :
    ((X → F) × ((Y → F) × (D → F))) →ₗ[Bit]
      ((X × Fin m ⊕ Y × Fin m ⊕ D × Fin m) → Bit) :=
  LinearMap.pi fun
    | .inl (x, i) =>
      ((LinearMap.proj i).comp (coord.toLinearMap.comp (LinearMap.proj x))).comp
        (LinearMap.fst Bit _ _)
    | .inr (.inl (y, i)) =>
      ((LinearMap.proj i).comp (coord.toLinearMap.comp (LinearMap.proj y))).comp
        ((LinearMap.fst Bit _ _).comp (LinearMap.snd Bit _ _))
    | .inr (.inr (d, i)) =>
      ((LinearMap.proj i).comp (coord.toLinearMap.comp (LinearMap.proj d))).comp
        ((LinearMap.snd Bit _ _).comp (LinearMap.snd Bit _ _))

theorem readingBits_first (v : (X → F) × ((Y → F) × (D → F))) (x : X) (i : Fin m) :
    readingBits X Y D coord v (.inl (x, i)) = coord (v.1 x) i := rfl

theorem readingBits_aux (v : (X → F) × ((Y → F) × (D → F))) (y : Y) (i : Fin m) :
    readingBits X Y D coord v (.inr (.inl (y, i))) = coord (v.2.1 y) i := rfl

theorem readingBits_data (v : (X → F) × ((Y → F) × (D → F))) (d : D) (i : Fin m) :
    readingBits X Y D coord v (.inr (.inr (d, i))) = coord (v.2.2 d) i := rfl

theorem readingBits_injective : Function.Injective (readingBits X Y D coord) := by
  intro v w h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext x
    exact coord.injective (funext fun i => congrFun h (.inl (x, i)))
  · funext y
    exact coord.injective (funext fun i => congrFun h (.inr (.inl (y, i))))
  · funext d
    exact coord.injective (funext fun i => congrFun h (.inr (.inr (d, i))))

#print axioms Andreev.Two.readingBits_first
#print axioms Andreev.Two.readingBits_aux
#print axioms Andreev.Two.readingBits_data
#print axioms Andreev.Two.readingBits_injective

end Andreev.Two
