import Grid.RSpaceChoiceTable

/-! Lift a deterministic arithmetic subroutine into the physical
choice machine without introducing any choices inside the subroutine. -/
namespace Grid.Register.RSpace.Choice
open Closed

abbrev Segment {α : Type} (m sub : List α) (f : ℕ) :=
  ∀ j, j < sub.length → m.get? (f+j) = sub.get? j

theorem Segment.left {α : Type} {m p q : List α} {f : ℕ} (h : Segment m (p++q) f) :
    Segment m p f := by
  intro j hj
  rw [h j (by simp; omega),List.get?_append hj]

theorem Segment.right {α : Type} {m p q : List α} {f : ℕ} (h : Segment m (p++q) f) :
    Segment m q (f+p.length) := by
  intro j hj
  rw [Nat.add_assoc,h (p.length+j) (by simp; omega),List.get?_append_right (by omega)]
  congr 1; omega

theorem Segment.at_zero {α : Type} {m l : List α} {f : ℕ} {a : α}
    (h : Segment m (a::l) f) : m.get? f = some a := by
  simpa only [Nat.add_zero,List.get?_cons_zero] using h 0 (by simp)

theorem Segment.tail {α : Type} {m l : List α} {f : ℕ} {a : α}
    (h : Segment m (a::l) f) : Segment m l (f+1) := by
  intro j hj
  simpa only [Nat.add_assoc,Nat.one_add,List.get?_cons_succ] using h (j+1) (by simp; omega)

def location (m : Table r) (n : ℕ) (b : Bool) (s : Store r) : TrackGraph.State r (2*(m.length+2)) :=
  (code ⟨n % (m.length+2),Nat.mod_lt _ (by omega)⟩ b,s)

theorem location_in {m : Table r} {n : ℕ} (h : n < m.length+2) (b : Bool) (s : Store r) :
    location m n b s = (code ⟨n,h⟩ b,s) := by simp [location,Nat.mod_eq_of_lt h]

abbrev Steps (m : Table r) (a : Fin (m.length+2)) := Relation.ReflTransGen (physical m a).Step

theorem step_local (m : Table r) (a : Fin (m.length+2)) (s : Store r) (f z : ℕ) (b : Bool)
    (hf : f < m.length+2) (hz : z < m.length+2) (com : Closed.Instruction r)
    (he : m.get? f = some (.local com)) (hc : (com.next s).pc = z) :
    (physical m a).Step (location m f b s) (location m z b (com.next s).store) := by
  rw [location_in hf,location_in hz]
  cases com with
  | act op n =>
    change n = z at hc
    subst n
    refine ⟨0,⟨code ⟨z,hz⟩ b,op.scanned (TrackGraph.Program.read s),op.output.head?⟩,?_,?_⟩
    · simp [physical,checkedWithEnd,he,Closed.Instruction.checked,hz]
    · exact congrArg (fun t => (code ⟨z,hz⟩ b,t)) (Closed.Atom.scanned_exact s op).symm
  | jumpIf e yes no =>
    change (if e.eval s then yes else no) = z at hc
    refine ⟨0,⟨code ⟨z,hz⟩ b,.stay,none⟩,?_,rfl⟩
    have H : e.observe (TrackGraph.Program.read s) = e.eval s := Closed.Test.observe_exact s e
    simp [physical,checkedWithEnd,he,Closed.Instruction.checked,H,hc,hz]

theorem deterministic_trace {p : Code r} {s t : Store r} {out : List Bool} (h : Code.Eval p s out t)
    (m : Table r) (a : Fin (m.length+2)) (b : Bool) (f z : ℕ)
    (seg : Segment m ((p.assemble f z).map Instruction.local) f)
    (hf : f+p.length ≤ m.length) (hz : z < m.length+2) :
    Steps m a (location m (p.entry f z) b s) (location m z b t) := by
  induction h generalizing f z with
  | skip => exact .refl
  | atom op s =>
    have he := seg.at_zero
    exact Relation.ReflTransGen.single (step_local m a s f z b (by omega) hz (.act op z) he rfl)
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
    have first := step_local m a s f (p.entry (f+1) z) b (by simp only [Code.length] at hf; omega) he'
      (.jumpIf e (p.entry (f+1) z) (q.entry (f+1+p.length) z)) seg.at_zero (by simp [Closed.Instruction.next,he])
    have rest := ih (f+1) z seg.tail.left (by simp only [Code.length] at hf; omega) hz
    exact Relation.ReflTransGen.head first rest
  | @no e p q s t _ he _ ih =>
    rw [Code.entry_branch]
    simp only [Code.assemble,List.singleton_append,List.map_cons,List.map_append] at seg
    have he' : q.entry (f+1+p.length) z < m.length+2 := by
      unfold Code.entry; split <;> (simp only [Code.length] at hf; omega)
    have first := step_local m a s f (q.entry (f+1+p.length) z) b (by simp only [Code.length] at hf; omega) he'
      (.jumpIf e (p.entry (f+1) z) (q.entry (f+1+p.length) z)) seg.at_zero (by simp [Closed.Instruction.next,he])
    have hr := seg.tail.right
    simp only [List.length_map,Code.assemble_length,List.length_singleton] at hr
    exact Relation.ReflTransGen.head first (ih _ _ hr (by simp only [Code.length] at hf; omega) hz)
  | @stop e p s he =>
    rw [Code.entry_repeat]
    simp only [Code.assemble,List.singleton_append,List.map_cons] at seg
    exact Relation.ReflTransGen.single (step_local m a s f z b (by simp only [Code.length] at hf; omega) hz
      (.jumpIf e (p.entry (f+1) f) z) seg.at_zero (by simp [Closed.Instruction.next,he]))
  | @again e p s t u _ _ he _ _ ih tail =>
    rw [Code.entry_repeat]
    have hs := seg
    simp only [Code.assemble,List.singleton_append,List.map_cons] at hs
    have hF : f < m.length+2 := by simp only [Code.length] at hf; omega
    have he' : p.entry (f+1) f < m.length+2 := by
      unfold Code.entry; split <;> (simp only [Code.length] at hf; omega)
    have first := step_local m a s f (p.entry (f+1) f) b hF he'
      (.jumpIf e (p.entry (f+1) f) z) hs.at_zero (by simp [Closed.Instruction.next,he])
    have rest := ih (f+1) f hs.tail (by simp only [Code.length] at hf; omega) hF
    exact Relation.ReflTransGen.head first (rest.trans (by simpa only [Code.entry_repeat] using tail f z seg hf hz))

end Grid.Register.RSpace.Choice
