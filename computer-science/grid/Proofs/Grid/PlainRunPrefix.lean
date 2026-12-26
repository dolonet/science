import Grid.PlainRunTape

/-! Determinism makes the halting run account for every reachable
prefix. The finite work alphabet also gives an explicit bit bound. -/
namespace Grid.PlainRun

open TrackGraph
variable {q a n : ℕ}

theorem unique_successor {M : LogGraph.Machine q a} (D : Deterministic M) (x : Fin n → Bool) :
    Relator.RightUnique (LogGraph.LocalStep M x) := by
  intro s t u ht hu
  obtain ⟨i,hi,ht₁,ht₂,ht₃,ht₄⟩ := ht
  obtain ⟨j,hj,hu₁,hu₂,hu₃,hu₄⟩ := hu
  cases D _ _ _ _ _ hi hj
  have hI := Option.some.inj (((moveHead_exact _ _ _).mpr ht₂).symm.trans
    ((moveHead_exact _ _ _).mpr hu₂))
  have hW := Option.some.inj (((moveHead_exact _ _ _).mpr ht₃).symm.trans
    ((moveHead_exact _ _ _).mpr hu₃))
  exact Prod.ext (ht₁.trans hu₁.symm) (Prod.ext hI (Prod.ext hW (ht₄.trans hu₄.symm)))

abbrev Prefix {q a n : ℕ} (M : LogGraph.Machine q a) (x : Fin n → Bool) :=
  Relation.ReflTransGen (LogGraph.LocalStep M x)

theorem Halts.all_prefixes {M : LogGraph.Machine q a} (H : Halts M) (D : Deterministic M)
    (x : List Bool) : ∃ t, Prefix M x.get (LogGraph.start M x.length) t ∧ Stopped M x.get t ∧
      ∀ u, Prefix M x.get (LogGraph.start M x.length) u → Prefix M x.get u t := by
  obtain ⟨t,ht,hs⟩ := H x
  refine ⟨t,ht,hs,fun u hu => ?_⟩
  rcases Relation.ReflTransGen.total_of_right_unique (unique_successor D x.get) hu ht with h | h
  · exact h
  · cases (Relation.reflTransGen_iff_eq hs.noStep).mp h
    exact .refl

def workBits (M : LogGraph.Machine q a) (n : ℕ) := LogGraph.workSize M n * a.size

theorem workBits_log (M : LogGraph.Machine q a) (n : ℕ) :
    workBits M n = (M.factor*a.size)*LogGraph.logWidth n := by
  simp [workBits,LogGraph.workSize,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

theorem work_address (M : LogGraph.Machine q a) (s : LogGraph.Config M n) :
    s.workHead.val < M.factor*LogGraph.logWidth n := s.workHead.isLt

end Grid.PlainRun
