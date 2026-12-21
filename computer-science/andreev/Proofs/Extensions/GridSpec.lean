import GridReadable
import ShortResult

namespace Andreev.Lines

open Andreev.Network DG285.Plane

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [DecidableEq K]
  {s n k : ℕ} {t : Tower F K} {u : Scheme F s} {acc : (Fin n → Bool) → Prop}

noncomputable def gridSymbol (g : KeptGrid t u k) (c : DG285.Grid.Circuit n s)
    (i : Fin n) (b : Bool) : K :=
  (rootProduct g.Z).eval (address t u c i) * symbol t u b

structure GridSpec (g : KeptGrid t u k) (c : DG285.Grid.Circuit n s)
    (a : ReadableTable K k acc) : Prop where
  cell : ∀ x y, a.matrix x y = true ↔ y ∈ paddedRow g.U g.Z (lists t u c) x
  addr : a.address = address t u c
  label : ∀ i b y, y ∈ a.symbols i b ↔ y = gridSymbol g c i b

#print axioms gridSymbol
#print axioms GridSpec

end Andreev.Lines
