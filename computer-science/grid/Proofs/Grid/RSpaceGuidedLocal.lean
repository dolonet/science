import Grid.RSpaceGuided

/-! A deterministic subroutine is unchanged by witness guidance and
returns the same untouched witness suffix. -/
namespace Grid.Register.RSpace.Choice
open Closed

theorem step_guided_local (m : Table r) (a : Fin (m.length+2)) (s : Closed.Store r)
    (w : List Bool) (f z : ℕ) (b : Bool)
    (hf : f < m.length+2) (hz : z < m.length+2) (com : Closed.Instruction r)
    (he : m.get? f = some (.local com)) (hc : (com.next s).pc = z) :
    guided m a (location m f b s,w) (location m z b (com.next s).store,w) := by
  apply guided_local w com _ (step_local m a s f z b hf hz com he hc)
  rw [location_in hf,pc_code]
  exact he

theorem deterministic_guided {p : Code r} {s t : Closed.Store r} {out : List Bool} (h : Code.Eval p s out t)
    (m : Table r) (a : Fin (m.length+2)) (b : Bool) (w : List Bool) (f z : ℕ)
    (seg : Segment m ((p.assemble f z).map Instruction.local) f)
    (hf : f+p.length ≤ m.length) (hz : z < m.length+2) :
    Guided m a (location m (p.entry f z) b s,w) (location m z b t,w) := by
  induction h generalizing f z with
  | skip => exact .refl
  | atom op s =>
    have he := seg.at_zero
    exact Relation.ReflTransGen.single (step_guided_local m a s w f z b (by omega) hz (.act op z) he rfl)
  | @seq p q s t u _ _ _ _ ip iq =>
    rw [Code.entry_seq]
    simp only [Code.assemble,List.map_append] at seg
    have hl := seg.left
    have hr := seg.right
    simp only [List.length_map,Code.assemble_length] at hr
    have hq : q.entry (f+p.length) z < m.length+2 := by
      unfold Code.entry; split <;> (simp only [Code.length] at hf; omega)
    exact (ip _ _ hl (by simp only [Code.length] at hf; omega) hq).trans
      (iq _ _ hr (by simp only [Code.length] at hf; omega) hz)
  | @yes e p q s t _ he _ ih =>
    rw [Code.entry_branch]
    simp only [Code.assemble,List.singleton_append,List.map_cons,List.map_append] at seg
    have he' : p.entry (f+1) z < m.length+2 := by
      unfold Code.entry; split <;> (simp only [Code.length] at hf; omega)
    have first := step_guided_local m a s w f (p.entry (f+1) z) b (by simp only [Code.length] at hf; omega) he'
      (.jumpIf e (p.entry (f+1) z) (q.entry (f+1+p.length) z)) seg.at_zero (by simp [Closed.Instruction.next,he])
    have rest := ih (f+1) z seg.tail.left (by simp only [Code.length] at hf; omega) hz
    exact Relation.ReflTransGen.head first rest
  | @no e p q s t _ he _ ih =>
    rw [Code.entry_branch]
    simp only [Code.assemble,List.singleton_append,List.map_cons,List.map_append] at seg
    have he' : q.entry (f+1+p.length) z < m.length+2 := by
      unfold Code.entry; split <;> (simp only [Code.length] at hf; omega)
    have first := step_guided_local m a s w f (q.entry (f+1+p.length) z) b (by simp only [Code.length] at hf; omega) he'
      (.jumpIf e (p.entry (f+1) z) (q.entry (f+1+p.length) z)) seg.at_zero (by simp [Closed.Instruction.next,he])
    have hr := seg.tail.right
    simp only [List.length_map,Code.assemble_length,List.length_singleton] at hr
    exact Relation.ReflTransGen.head first (ih _ _ hr (by simp only [Code.length] at hf; omega) hz)
  | @stop e p s he =>
    rw [Code.entry_repeat]
    simp only [Code.assemble,List.singleton_append,List.map_cons] at seg
    exact Relation.ReflTransGen.single (step_guided_local m a s w f z b (by simp only [Code.length] at hf; omega) hz
      (.jumpIf e (p.entry (f+1) f) z) seg.at_zero (by simp [Closed.Instruction.next,he]))
  | @again e p s t u _ _ he _ _ ih tail =>
    rw [Code.entry_repeat]
    have hs := seg
    simp only [Code.assemble,List.singleton_append,List.map_cons] at hs
    have hF : f < m.length+2 := by simp only [Code.length] at hf; omega
    have he' : p.entry (f+1) f < m.length+2 := by
      unfold Code.entry; split <;> (simp only [Code.length] at hf; omega)
    have first := step_guided_local m a s w f (p.entry (f+1) f) b hF he'
      (.jumpIf e (p.entry (f+1) f) z) hs.at_zero (by simp [Closed.Instruction.next,he])
    have rest := ih (f+1) f hs.tail (by simp only [Code.length] at hf; omega) hF
    exact Relation.ReflTransGen.head first (rest.trans (by simpa only [Code.entry_repeat] using tail f z seg hf hz))


end Grid.Register.RSpace.Choice
