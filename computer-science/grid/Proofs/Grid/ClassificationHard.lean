import Grid.SingleTargets
import Grid.PlainRun
import Grid.ClosedGraphReduction

/-! Complexity classes for DNF recognition. The output tape is write-only.
Every reduction must terminate on every bit string and return a well-formed
one-dimensional instance, including on negative inputs. -/
namespace Grid.Classification
open Languages Recognize RectReader
abbrev Bits := List Bool

def LogWriter (L : Language) (policy : Policy) (width : ℕ) : Prop :=
  ∃ r n, ∃ M : Closed.FiniteMachine r n, ∃ A K d : ℕ, ∀ x : Bits,
    ∃ (out : Bits) (t : Closed.State r),
      M.Path ⟨0,Closed.Store.start r x⟩ out t ∧ M.stepState t = none ∧
      (∀ seen u, M.Path ⟨0,Closed.Store.start r x⟩ seen u →
        Closed.Machine.cells u.store ≤ A*LogGraph.logWidth x.length) ∧
      out.length ≤ K*(x.length+1)^d ∧
      OnRow (widthAtMost width) out ∧ Reduction policy out (L x)

def TimeWriter (L : Language) (policy : Policy) : Prop :=
  ∃ (M : ApproxRun.BitMachine) (K d : ℕ), ∀ x : Bits,
    ∃ out, (M.run K d x).1 = some out ∧
      OnRow (widthAtMost 3) out ∧ Reduction policy out (L x)

def CompleteNL (policy : Policy) : Prop :=
  (∀ k : Target, InNL (TargetLanguage policy k)) ∧ ∀ L, InNL L → LogWriter L policy 2

def CompleteP (policy : Policy) : Prop :=
  (∀ k : Target, InP (TargetLanguage policy k)) ∧ ∀ L, InP L → LogWriter L policy 3

def CompleteCoNP (policy : Policy) : Prop :=
  (∀ k : Target, InCoNP (TargetLanguage policy k)) ∧ ∀ L, InCoNP L → TimeWriter L policy

theorem logarithmic (n c : ℕ) :
    96*(c*(n+2).size+1) ≤ 96*(c+1)*LogGraph.logWidth n := by
  rw [Nat.mul_assoc,← Closed.Graph.width_size, Nat.add_mul,one_mul]
  have : 1 ≤ LogGraph.logWidth n := Nat.succ_pos _
  omega

theorem graph {L : Language} (h : InNL L) :
    LogWriter L (widthAtMost 2) 2 ∧ LogWriter L (signsAtMost 1 1) 2 := by
  obtain ⟨q,a,M,K,d,hM⟩ := Closed.Graph.nl_finite_reduction h
  constructor
  all_goals
    refine ⟨_,_,(Closed.Graph.wireProgram M).finiteMachine,96*(Closed.Graph.scale M+1),K,d,fun x => ?_⟩
    obtain ⟨hl,hs,hw,t,hp,ht,hu⟩ := hM x
    refine ⟨_,t,hp,ht,fun seen u e => (hu seen u e).trans (logarithmic _ _),hl,hw.1,?_⟩
  · exact hw
  · exact hs

theorem three : CompleteCoNP (widthAtMost 3) := by
  refine ⟨fun k => (SingleTape.negative.2 k).2.1,fun L h => ?_⟩
  obtain ⟨M,K,d,H⟩ := SingleTape.negative.1 L h
  refine ⟨M,K,d,fun x => ?_⟩
  obtain ⟨out,he,hr,_⟩ := H x
  exact ⟨out,he,hr.1,hr⟩

theorem both {p q : ℕ} (hm : 2 ≤ min p q) : CompleteCoNP (signsAtMost p q) := by
  refine ⟨fun k => (SingleTape.negative.2 k).2.2 p q hm,fun L h => ?_⟩
  obtain ⟨M,K,d,H⟩ := SingleTape.negative.1 L h
  refine ⟨M,K,d,fun x => ?_⟩
  obtain ⟨out,he,hr,hs⟩ := H x
  have E := hs (p-2) (q-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ p),Nat.sub_add_cancel (by omega : 2 ≤ q)] at E
  exact ⟨out,he,hr.1,E⟩

end Grid.Classification
