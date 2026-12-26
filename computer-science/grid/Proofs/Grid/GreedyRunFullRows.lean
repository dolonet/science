import Grid.ApproxRunCodec
import Grid.ApproxRunTransfer

/-! The positive-arity optimizer protocol admits a simple feasible
writer for every input and both modes. It can use one full assignment
per true row, so feasibility alone does not give a good ratio. -/
namespace Grid.GreedyRun.FullRows
open ApproxRun Complexity

def template {n : ℕ} (x : Image n) : Template n :=
  ⟨x,fun i => !(x i),fun i => i.val == 0⟩

@[simp] theorem template_mask {n : ℕ} (x : Image n) (i : Fin n) :
    (template x).mask i = some (x i) := by
  cases h : x i <;> simp [template,Template.mask,h]

theorem template_pattern {n : ℕ} (x : Image n) (i : Fin n) :
    (template x).pattern i.val = some (x i) := by simp [Template.pattern,i.isLt]

theorem template_good {n : ℕ} (hn : 0 < n) (x : Image n) (full : Bool) :
    (template x).Good full where
  consistent i := by
    cases h : x i <;> simp [template,h]
  first := by
    have H := template_pattern x ⟨0,hn⟩
    exact H ▸ Option.some_ne_none _
  anyStart := ⟨⟨0,hn⟩,rfl⟩
  fits s h i _ := by
    have hs : s.val = 0 := eq_of_beq h
    simpa only [hs,zero_add] using i.isLt
  allStarts _ s H := by
    let j : Fin n := ⟨n-1,by omega⟩
    have hs := H j (by simp)
    have he : s.val = 0 := by change s.val+(n-1) < n at hs; omega
    change (s.val == 0) = true
    rw [he]
    rfl

theorem template_accepts {n : ℕ} (hn : 0 < n) (x y : Image n) :
    (template x).accepts y ↔ y = x := by
  have E (s : Fin n) (h : (template x).starts s = true) :
      (fun i : Fin n => if s.val ≤ i.val then (template x).pattern (i.val-s.val) else none) =
        fun i => some (x i) := by
    have hs : s.val = 0 := eq_of_beq h
    funext i
    simp only [hs,Nat.zero_le,if_true,Nat.sub_zero,template_pattern]
  constructor
  · rintro ⟨s,h,hy⟩
    rw [E s h] at hy
    exact funext fun i => hy i _ rfl
  · rintro rfl
    refine ⟨⟨0,hn⟩,rfl,?_⟩
    rw [E ⟨0,hn⟩ rfl]
    intro i b h
    exact Option.some.inj h

def rows (T : Truth) : List (Template T.arity) :=
  ((List.finRange (2^T.arity)).filter T.at).map (fun i => template (Tripartite.inputRow T.arity i))

theorem rows_feasible (T : Truth) (hn : 0 < T.arity) (full : Bool) :
    Feasible T full (rows T) := by
  refine ⟨?_,?_⟩
  · intro t h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact template_good hn _ full
  · intro x
    constructor
    · rintro ⟨i,hi,rfl⟩
      refine ⟨template (Tripartite.inputRow T.arity i),List.mem_map.mpr ⟨i,?_,rfl⟩,?_⟩
      · exact List.mem_filter.mpr ⟨List.mem_finRange _,hi⟩
      · exact (template_accepts hn _ _).mpr rfl
    · rintro ⟨t,ht,hy⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      exact ⟨i,(List.mem_filter.mp hi).2,((template_accepts hn _ _).mp hy).symm⟩

theorem rows_parse (T : Truth) (hn : 0 < T.arity) :
    readTemplates T.arity (serialize (rows T)) = some (rows T) :=
  readTemplates_written hn _

theorem rows_size (T : Truth) : (serialize (rows T)).length ≤ 3*T.arity*T.bits.length := by
  rw [serialize_length,frameSize,T.full]
  apply Nat.mul_le_mul_left
  simpa only [rows,List.length_map,List.length_finRange] using
    List.length_filter_le T.at (List.finRange (2^T.arity))

/-- The witness writer is a total function on explicit bit lists.
Positive-arity well-formed inputs have both a parsed and a feasible
answer. The theorem places no optimization requirement on this writer. -/
def witness (bits : List Bool) : Option (List Bool) :=
  (readTruth bits).map (fun T => serialize (rows T))

theorem witness_feasible (T : Truth) (hn : 0 < T.arity) (full : Bool) :
    ∃ raw ts, witness T.bits = some raw ∧
      readTemplates T.arity raw = some ts ∧ Feasible T full ts :=
  ⟨_,_,by rw [witness,(readTruth_exact T.bits T).mpr rfl]; rfl,
    rows_parse T hn,rows_feasible T hn full⟩

end Grid.GreedyRun.FullRows
