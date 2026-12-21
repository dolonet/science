import WideSetup
import WideLength

namespace Andreev.Bit.WideFamily

open DG285.Membership.FieldInput

variable {u : UniversalFamily} {I : Type*}

theorem point {i : WideFamily u}
    (room : (u.constant : ℝ) * (((i.size.val : ℝ) + 2) * Real.logb 2 ((i.size.val : ℝ) + 2))
      ≤ pointBound (Q i.f) i.k) :
    i.setup.Point := by
  have hq : 2 ≤ Q i.f :=
    i.hp.out.two_le.trans (Nat.le_self_pow i.irr.out.natDegree_pos.ne' _)
  unfold UniversalFamily.constant at room
  push_cast at room
  exact ((point_room hq).mp ((point_family u i.size).trans room)).2

theorem length (i : WideFamily u) : i.word.length ≤ 22 * (Q i.f)^2 :=
  i.shorter.trans (i.setup.word_length.trans (Nat.mul_le_mul_right _ (by decide)))

theorem supplied_length (i : WideFamily u) (U : Finset (AdjoinRoot i.f)) :
    (i.supplied U).length ≤ 22 * (Q i.f)^2 := by
  refine le_trans ?_ (i.setup.supplied_length U)
  simp only [supplied, WideInput.supplied, withRows, wordPair_length]
  exact Nat.add_le_add_right i.shorter _

theorem supplied_time (s : I → WideFamily u) (U : ∀ i, Finset (AdjoinRoot (s i).f)) :
    WordTime (fun i => (s i).supplied (U i)) (fun i => (s i).word) :=
  WordTime.fst _ (fun i => rowMask (s i).setup.a.number (U i))

theorem advised (s : I → WideFamily u) (room : ∀ i, (s i).setup.Point) :
    ∃ (U : ∀ i, Finset (AdjoinRoot (s i).f)) (w : ∀ i, (s i).Table),
      WideInput.Timed (fun i => (s i).supplied (U i)) (fun i => (s i).setup) w := by
  obtain ⟨U,w,t,_⟩ := (WideInput.point_graph (fun i => (s i).setup) room).fromWord
    ((setup_time u).reindex s) (fun i => (s i).shorter)
  exact ⟨U,w,t⟩

#print axioms point
#print axioms length
#print axioms supplied_length
#print axioms supplied_time
#print axioms advised

end Andreev.Bit.WideFamily
