import SingleWord
import PrescribedTime

namespace Andreev.Bit.WideInput

open Andreev.Network Andreev.Network.Native DG285.Membership.FieldInput

/-- At or below the cutoff, the canonical input already has the required cap. -/
theorem low_built {I : Type*} (s : I → WideInput) (can : ∀ i, (s i).Canonical)
    (low : ∀ i, (s i).cap ≤ Q (s i).a.f / 3) : Built s := by
  have cap_eq : (fun i => (s i).cap) = fun i => (s i).a.k := by
    funext i
    exact (min_eq_left (low i)).symm.trans (can i).symm
  let a := fun i => (s i).a
  obtain ⟨r, time⟩ := BuildInput.construct
  have env : WordTime (fun i => (s i).word) (fun i => (a i).word) :=
    (WordTime.self (fun i => (s i).word)).left
  let atCap (k : I → ℕ) : Prop :=
    ∃ r : ∀ i, GraphTable (graph (a i).c) (AdjoinRoot (a i).f) (k i),
      GraphTableTime (fun i => (s i).word) (fun i => vertexNum (a i).n (a i).m)
        (fun i => Numbering.fin (a i).n) (fun i => (a i).number) r
  change atCap (fun i => (s i).cap)
  rw [cap_eq]
  refine ⟨fun i => r (a i), time.address.pull a env, time.cells.pull a env,
    time.bits.pull a env, ?_⟩
  intro J G _ w u f input colors
  classical
  -- Package the data used by the forward map in the universe of BuildInput.
  let Case := Σ b : BuildInput, {c // (graph b.c).Passes c} × List G
  let pack (j : J) : Case := ⟨a (u j), f j, w j⟩
  let R := Set.range pack
  let select (i : R) : J := Classical.choose i.property
  have selected (i : R) : pack (select i) = i.val := Classical.choose_spec i.property
  let base (i : R) := i.val.1
  let coloring (i : R) := i.val.2.1
  let tape (i : R) := i.val.2.2
  have env' : WordTime tape (fun i => (base i).word) :=
    ((input.trans (env.reindex u)).reindex select).congr
      (fun i => congrArg (fun c : Case => c.2.2) (selected i))
      (fun i => congrArg (fun c : Case => c.1.word) (selected i))
  let colorWord (c : Case) : List Bool :=
    numericTable (fun j => colorNum.rank
      (c.2.1.val ((vertexNum c.1.n c.1.m).elem j)))
  change WordTime w (fun j => colorWord (pack j)) at colors
  have colors' : WordTime tape (fun i : R => colorWord i.val) :=
    (colors.reindex select).congr
      (fun i => congrArg (fun c : Case => c.2.2) (selected i))
      (fun i => congrArg colorWord (selected i))
  exact (time.forward R base coloring env' colors').reindex
    (fun j => ⟨pack j, ⟨j, rfl⟩⟩)

end Andreev.Bit.WideInput

#print axioms Andreev.Bit.WideInput.low_built
