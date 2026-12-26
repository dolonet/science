import Grid.ClosedInit

/-! Once the fixed registers have been allocated, a suffix assembled
from nonallocating instructions cannot leave its own code region or
grow a work tape. This holds for every prefix, including a nonterminating
one, without an assumption about the result computed by the suffix. -/
namespace Grid.Closed
open Code Machine Macro

def Instruction.labels : Instruction r → List ℕ
  | .act _ k => [k]
  | .jumpIf _ k l => [k,l]

theorem Instruction.next_label (a : Instruction r) (s : Store r) : (a.next s).pc ∈ a.labels := by
  cases a with
  | act => simp [next,labels]
  | jumpIf => simp only [next,labels,List.mem_cons,List.mem_singleton]; split <;> simp

theorem Code.entry_between (p : Code r) {a b f z : ℕ} (hf : a ≤ f) (hf' : f ≤ b)
    (hz : a ≤ z) (hz' : z ≤ b) : a ≤ p.entry f z ∧ p.entry f z ≤ b := by
  unfold Code.entry
  split
  · exact ⟨hz,hz'⟩
  · exact ⟨hf,hf'⟩

theorem Code.assemble_between (p : Code r) {a b f z : ℕ} (hf : a ≤ f) (hf' : f+p.length ≤ b)
    (hz : a ≤ z) (hz' : z ≤ b) : ∀ op ∈ p.assemble f z, ∀ k ∈ Instruction.labels op, a ≤ k ∧ k ≤ b := by
  induction p generalizing f z with
  | skip => simp [assemble]
  | atom x =>
    intro op ho k hk
    simp only [assemble,List.mem_singleton] at ho
    subst op
    simp only [Instruction.labels,List.mem_singleton] at hk
    subst k
    exact ⟨hz,hz'⟩
  | seq p q hp hq =>
    simp only [Code.length] at hf'
    intro op ho
    simp only [assemble,List.mem_append] at ho
    have he := q.entry_between (by omega : a ≤ f+p.length) (by omega : f+p.length ≤ b) hz hz'
    rcases ho with h | h
    · exact hp hf (by omega) he.1 he.2 _ h
    · exact hq (by omega) (by omega) hz hz' _ h
  | branch test p q hp hq =>
    simp only [Code.length] at hf'
    have he := p.entry_between (by omega : a ≤ f+1) (by omega : f+1 ≤ b) hz hz'
    have he' := q.entry_between (by omega : a ≤ f+1+p.length) (by omega : f+1+p.length ≤ b) hz hz'
    intro op ho
    simp only [assemble,List.mem_append,List.mem_singleton] at ho
    rcases ho with (rfl | h | h)
    · intro k hk
      simp only [Instruction.labels,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with (rfl | rfl) <;> assumption
    · exact hp (by omega) (by omega) hz hz' _ h
    · exact hq (by omega) (by omega) hz hz' _ h
  | repeatWhile test p hp =>
    simp only [Code.length] at hf'
    have he := p.entry_between (by omega : a ≤ f+1) (by omega : f+1 ≤ b) hf (by omega : f ≤ b)
    intro op ho
    simp only [assemble,List.mem_append,List.mem_singleton] at ho
    rcases ho with (rfl | h)
    · intro k hk
      simp only [Instruction.labels,List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with (rfl | rfl)
      · exact he
      · exact ⟨hz,hz'⟩
    · exact hp (by omega) (by omega) hf (by omega) _ h

namespace Machine

theorem suffix_size {p : Code r} {m : Machine r} (h : p.noExtend = true)
    {f z : ℕ} (hf : m.length = f+ p.length) (hz : z = m.length)
    (place : Segment m (p.assemble f z) f) {s t : State r} {out : List Bool}
    (hp : f ≤ s.pc) (hs : Path m s out t) : (∀ i, (t.store.work i).size = (s.store.work i).size) := by
  induction hs with
  | nil => intro i; rfl
  | @cons s v t _ _ he _ ih =>
    obtain ⟨op,ho,hr⟩ := step_next he
    obtain ⟨hn,_⟩ := List.get?_eq_some.mp ho
    let j := s.pc-f
    have hj : j < (p.assemble f z).length := by simp [j]; omega
    have hidx : f+j = s.pc := by dsimp [j]; omega
    have hw := place j hj
    rw [hidx,ho] at hw
    have hm := List.get?_mem hw.symm
    have hb : ∀ k ∈ op.labels, f ≤ k ∧ k ≤ m.length :=
      p.assemble_between (le_refl f) hf.ge (by omega) hz.le op hm
    have hv : f ≤ v.pc := by rw [← hr]; exact (hb _ (op.next_label s.store)).1
    have hx : op.noExtend = true := by
      have hd : (p.assemble f z).all Instruction.noExtend = true := (p.assemble_noExtend f z).trans h
      exact (List.all_eq_true.mp hd) _ hm
    intro i
    rw [ih hv,← hr]
    exact Instruction.next_size _ _ hx _

end Machine

namespace Macro

theorem prepare_suffix_prefix (i : Fin r) (scale : ℕ) (input : List Bool) (p : Code r) (hp : p.noExtend = true)
    {seen : List Bool} {u : State r} (hu : ((prepare i scale) ≫ₛ p).compile.Path ⟨0,Store.start r input⟩ seen u) :
    Machine.cells u.store ≤ r*(max 1 scale*(input.length+2).size+1) := by
  let init := prepare i scale
  let m := (init ≫ₛ p).compile
  let mid := p.entry init.length (init.length+p.length)
  have he : init.entry 0 mid = 0 := by
    have hpos : init.length ≠ 0 := by simp [init,prepare,lengthPlusTwo,Code.length,bump,carry]
    simp [Code.entry,hpos]
  have hs : m.Segment (init.assemble 0 mid ++ p.assemble init.length (init.length+p.length)) 0 := by
    simpa only [m,Code.compile,Code.assemble,Code.length,Nat.zero_add,mid] using Segment.self m
  have ha := (prepare_eval i scale input).path hs.left
  rw [he] at ha
  change m.Path ⟨0,Store.start r input⟩ seen u at hu
  have hmid : mid = init.length := by simp [mid,Code.entry]
  have hbound := initialStore_bound i scale input
  apply Machine.cells_le
  intro j
  rcases ha.compare hu with ⟨b,hb⟩ | ⟨b,hb⟩
  · have hm : m.length = init.length+p.length := by simp [m,Code.compile,Code.length]
    have hplace := hs.right
    rw [Code.assemble_length,Nat.zero_add] at hplace
    have hj := suffix_size hp hm hm.symm hplace (by simp [hmid]) hb j
    exact hj.le.trans (hbound j)
  · exact (hb.size_mono j).trans (hbound j)

end Macro
end Grid.Closed
