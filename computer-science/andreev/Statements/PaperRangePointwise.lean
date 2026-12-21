import PaperRangeDeterministic
import PointSingle

namespace Andreev.Paper

open Andreev.Bit Andreev.Network DG285.Membership.FieldInput

/-- At these fixed field orders and caps the masks may be chosen
nonuniformly. Each is supplied once, before witness or program inputs. -/
theorem proposition1 :
    ∃ (u : UniversalFamily) (ε : ℝ), 0 < ε ∧ ProgramTime ∧
      (∀ (K : Type) [Field K] [Fintype K] (k : ℕ), k < Fintype.card K →
        TablesAt u K k (fun s => (s : ℝ) ≤ ε * pointBound (Fintype.card K) k)
          (fun s => programScale s ≤ ε * pointBound (Fintype.card K) k)) ∧
      (∀ (I : Type) (a : I → RangeCircuit),
        (∀ i, ((a i).s : ℝ) ≤ ε * pointBound (a i).q (a i).k) →
        ∃ (room : ∀ i, (a i).Room) (U : ∀ i, Finset (AdjoinRoot (a i).f))
          (w : ∀ i, (a i).Table),
          WideInput.Cost
            (fun i => withRows (a i).word ((a i).wide (room i)).a.number (U i))
            (fun i => (a i).wide (room i)) w) ∧
      (∀ (I : Type) (a : I → RangeFamily),
        (∀ i, programScale (a i).size ≤ ε * pointBound (a i).q (a i).k) →
        ∃ (room : ∀ i, (a i).Room u) (U : ∀ i, Finset (AdjoinRoot (a i).f))
          (w : ∀ i, (a i).Table u),
          WideFamily.Cost
            (fun i => withRows (a i).word (Numbering.ofEquiv (index (a i).f (a i).monic)) (U i))
            (fun i => (a i).wide u (room i)) w) := by
  obtain ⟨u⟩ := universal_circuit
  obtain ⟨ε, pos, factor⟩ := point_epsilon u
  refine ⟨u, ε, pos, ToProgram.order, ?_, ?_, ?_⟩
  · intro K _ _ k below
    refine ⟨?_, ?_⟩
    · intro s n m hs c hm range
      exact point_field hs c hm K below (factor (Nat.cast_nonneg _) range).1
    · intro s range
      exact point_common u s K below (factor (programScale_nonneg s) range).2
  · intro I a ha
    have budget (i : I) := (factor (Nat.cast_nonneg _) (ha i)).1
    have room (i : I) : (a i).Room := ((point_room (a i).order_ge_two).mp (budget i)).1
    obtain ⟨U, w, _, cost⟩ := point_single (fun i => (a i).wide (room i))
      (fun i => (a i).wide_canonical (room i)) budget
    exact ⟨room, U, w, cost⟩
  · intro I a ha
    have budget (i : I) := (factor (programScale_nonneg (a i).size) (ha i)).2
    have room (i : I) : (a i).Room u := by
      have bound := budget i
      unfold UniversalFamily.constant at bound
      push_cast at bound
      exact ((point_room (a i).order_ge_two).mp ((point_family u (a i).size).trans bound)).1
    obtain ⟨U, w, cost⟩ := WideFamily.point_cost (fun i => (a i).wide u (room i)) budget
    exact ⟨room, U, w, cost⟩

#print axioms proposition1

end Andreev.Paper
