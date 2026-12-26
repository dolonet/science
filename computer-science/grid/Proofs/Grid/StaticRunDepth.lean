import Grid.StaticRunStep

/-! Program depth is computed from its static syntax. The current
focus adds at most one live name per descent, and every descent uses
one level of that syntax, even at a discarded row. -/
namespace Grid.Physical.Static.Run
open Scan Direct Dispatch
variable {a b d B m t : ℕ}

def height : {a b : ℕ} → Script a b → ℕ
  | _,_,.bit _ | _,_,.equal .. | _,_,.narrow .. | _,_,.consult .. | _,_,.peek _ => 1
  | _,_,.flip p => height p+1
  | _,_,.fork _ p q => max (height p) (height q)+1
  | _,_,.cells _ p => height p+1
  | _,_,.rows _ p => height p+1
  | _,_,.refs _ _ p => height p+1

theorem height_pos (p : Script a b) : 1 ≤ height p := by
  cases p <;> simp only [height] <;> omega

theorem expand_height (A : Input B d m t) (v : Fin m → Bool) (u : Sub a b m t) (p : Script a b) :
    (expand A v u p).height ≤ height p := by
  induction p with
  | bit | equal | narrow | consult | peek => exact le_rfl
  | flip _ ih => exact Nat.add_le_add_right (ih _) 1
  | fork z p q hp hq =>
    simp only [expand,Dispatch.Tree.height,height]
    exact Nat.add_le_add_right (max_le_max (hp _) (hq _)) _
  | cells f p ih => exact many_height _ _ _ (fun j => ih _)
  | rows f p ih =>
    rw [expand,Direct.raw,height]
    apply many_height
    intro j
    split
    · exact ih _
    · exact height_pos p
  | refs z u p ih => exact many_height _ _ _ (fun j => ih _)

def names (q : Focus m t) := q.a+q.b

theorem child_bounds (A : Input B d m t) (u : Env a b m t) (p : Script a b) (k : Mark B)
    {q : Focus m t} (h : child A u p k = some q) :
    names q ≤ a+b+1 ∧ height q.script+1 ≤ height p := by
  cases p <;> cases k <;> simp only [child] at h <;> try contradiction
  all_goals
    try (split at h <;> try contradiction)
    try (split at h <;> try contradiction)
  all_goals
    simp only [Option.some.injEq] at h
    subst q
    simp only [names,Focus.start,height]
    try omega
  exact ⟨by omega,Nat.add_le_add_right (height_pos _) _⟩

theorem down_bounds (A : Input B d m t) (p q : Focus m t) (k : Mark B)
    (h : down A p k = some q) : names q ≤ names p+1 ∧ height q.script+1 ≤ height p.script :=
  child_bounds A p.env p.script k h

theorem locate_names (A : Input B d m t) (p : Focus m t) (r : Stack B) (q : Focus m t)
    (h : locate A p r = some q) :
    names q ≤ names p+r.length ∧ height q.script+r.length ≤ height p.script := by
  induction r generalizing q with
  | nil =>
    have he := Option.some.inj (show some p = some q from h)
    subst q
    simp
  | cons k r ih =>
    rw [locate_cons] at h
    cases he : locate A p r with
    | none => rw [he] at h; contradiction
    | some z =>
      rw [he] at h
      obtain ⟨hn,hh⟩ := ih z he
      obtain ⟨hn',hh'⟩ := down_bounds A z q k h
      rw [List.length_cons]
      exact ⟨by omega,by omega⟩

theorem drive_bound (A : Input B d m t) (v : Fin m → Bool) (f : Action (Direct.Op m t))
    (o : Oracle m t) (h : OracleAgrees f o) (q : Focus m t) (k : ℕ) (s : List Bool) :
    depth (drive A v f o q k (.enter [],s)).1 ≤ height q.script := by
  rw [drive_exact A v f o h]
  have he := expand_height A v q.env.asSub q.script
  exact (Dispatch.machine f (q.view A v) (height q.script) (q.view A v).weight he le_rfl s).2 k

end Grid.Physical.Static.Run
