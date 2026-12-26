import Grid.GraphTapeSpace

/-! Live stack snapshots of the signed-address interpreter. They are
proof objects and are not accumulated by the generator. -/
namespace Grid.LogGraph.Tape
open Complexity.Stream
variable {states alphabet : ℕ}

def snapshots (f : File) : Expr → List ℕ → List (List ℕ)
  | .plus x y, s =>
    snapshots f x s ++ snapshots f y (x.execute f s) ++ [(.plus x y : Expr).execute f s]
  | e, s => [s,e.execute f s]

theorem snapshot_bound (f : File) (e : Expr) (s t : List ℕ)
    (ht : t ∈ snapshots f e s) {B : ℕ} (hB : ∀ a ∈ s, a ≤ B) :
    t.length ≤ s.length+e.peak ∧ ∀ a ∈ t, a ≤ max B (e.largest f) := by
  induction e generalizing s t B with
  | zero =>
    simp only [snapshots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> simp only [Expr.execute,Expr.peak,Expr.largest,List.length_cons]
    · exact ⟨Nat.le_succ _,fun a ha => (hB a ha).trans (le_max_left ..)⟩
    · exact ⟨le_rfl,fun a ha => (List.mem_cons.mp ha).elim
        (fun h => h ▸ Nat.zero_le _) (fun h => (hB a h).trans (le_max_left ..))⟩
  | one =>
    simp only [snapshots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> simp only [Expr.execute,Expr.peak,Expr.largest,List.length_cons]
    · exact ⟨Nat.le_succ _,fun a ha => (hB a ha).trans (le_max_left ..)⟩
    · exact ⟨le_rfl,fun a ha => (List.mem_cons.mp ha).elim
        (fun h => h ▸ le_max_right ..) (fun h => (hB a h).trans (le_max_left ..))⟩
  | read r =>
    simp only [snapshots,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl <;> simp only [Expr.execute,Expr.peak,Expr.largest,List.length_cons]
    · exact ⟨Nat.le_succ _,fun a ha => (hB a ha).trans (le_max_left ..)⟩
    · exact ⟨le_rfl,fun a ha => (List.mem_cons.mp ha).elim
        (fun h => h ▸ le_max_right ..) (fun h => (hB a h).trans (le_max_left ..))⟩
  | plus x y hx hy =>
    have ex : x.eval f ≤ x.largest f := by
      induction x with
      | zero => rfl
      | one => exact le_rfl
      | read _ => exact le_rfl
      | plus _ _ _ _ => exact le_max_right ..
    simp only [snapshots,List.mem_append,List.mem_singleton] at ht
    rcases ht with (hl|hr)|rfl
    · obtain ⟨hl,hm⟩ := hx s t hl hB
      exact ⟨hl.trans (Nat.add_le_add_left (le_max_left ..) _),
        fun a ha => (hm a ha).trans (max_le_max le_rfl
          ((le_max_left ..).trans (le_max_left ..)))⟩
    · have hstack : ∀ a ∈ x.execute f s, a ≤ max B (x.largest f) := by
        intro a ha
        rw [Expr.exec_eval,List.mem_cons] at ha
        exact ha.elim (fun h => h ▸ ex.trans (le_max_right ..))
          (fun h => (hB a h).trans (le_max_left ..))
      obtain ⟨hl,hm⟩ := hy _ _ hr hstack
      refine ⟨?_,fun a ha => (hm a ha).trans ?_⟩
      · rw [Expr.exec_eval,List.length_cons] at hl
        have hP : y.peak+1 ≤ (.plus x y : Expr).peak := le_max_right ..
        omega
      · exact max_le
          (max_le (le_max_left ..) ((le_max_left ..).trans ((le_max_left ..).trans (le_max_right ..))))
          ((le_max_right ..).trans ((le_max_left ..).trans (le_max_right ..)))
    · rw [Expr.exec_eval]
      refine ⟨?_,?_⟩
      · simp only [List.length_cons,Expr.peak]
        have := Nat.le_add_left 1 y.peak
        omega
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact (show (.plus x y : Expr).eval f ≤ (.plus x y : Expr).largest f from
            le_max_right ..).trans (le_max_right ..)
        · exact (hB a ha).trans (le_max_left ..)

theorem signed_snapshots (M : Machine states alphabet) (x : List Bool)
    (r : Record) (hr : r ∈ signedRecords M x.get) (b : Block) (hb : b ∈ code r.1)
    (e : Expr) (he : e ∈ b.pos ++ b.neg) (s : List ℕ) (hs : s ∈ snapshots r.2 e []) :
    s.length ≤ 34 ∧ ∀ a ∈ s, a.size ≤ wordBits M x.length := by
  obtain ⟨hp,hl⟩ := exact_stack_bits M x.get r hr b hb e he
  obtain ⟨hn,hw⟩ := snapshot_bound r.2 e [] s hs (B:=0) (by simp)
  have hn' : s.length ≤ e.peak := by simpa only [List.length_nil,zero_add] using hn
  refine ⟨hn'.trans hp,fun a ha => Nat.size_le.mpr (?_)⟩
  exact ((hw a ha).trans_eq (max_eq_right (Nat.zero_le _))).trans_lt hl

/-- All live storage allowances apply to the same binary writer.
Powers, pair loops and local reads may reuse their allocated words.
The data driving reachability are read-only and the sink is external. -/
theorem binary_with_resources (M : Machine states alphabet) (x : List Bool) :
    decodeStream (bitList M x) = some (vertexCount M x.length+3,tape (signedRecords M x.get)) ∧
    realizes (vertexCount M x.length+3) 1 1 2
      (instanceScale M x.get) (signedRecords M x.get) (Accepts M x.get) ∧
    workspaceBits M x.length ≤ workspaceConstant M * logWidth x.length ∧
    (bitList M x).length ≤ (2*wordBits M x.length+1) +
        (2*polynomialScale M x.length)*(2*(3*(wordBits M x.length+2)+1)) :=
  ⟨(binary_reduction M x).1,(binary_reduction M x).2,
    logarithmic_workspace M x.length,stream_length M x⟩

end Grid.LogGraph.Tape
