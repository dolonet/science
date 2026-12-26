import Grid.RSpaceGuidedReplay

/-! Reconstruct one finite witness from each arbitrary reachable
prefix of the physical choice machine. Terminal EOF is permanent, so
the reconstruction never inserts a bit after an end transition. -/
namespace Grid.Register.RSpace.Choice
open Closed

theorem eof_step_end {m : Table r} {a : Fin (m.length+2)}
    {s : TrackGraph.State r (2*(m.length+2))} {z o f : ℕ}
    {c : LocalCommand r (2*(m.length+2))}
    (hp : m.get? (pc s.1).val = some (.request z o f))
    (hc : (physical m a).transition s.1 (TrackGraph.Program.read s.2) 2 = some c) :
    atEnd (TrackGraph.Program.applyCommand s c).1 = true := by
  have hk : (if atEnd s.1 then (2 : Fin 3) else 2) = 2 := by simp
  simp only [physical,checkedWithEnd,hp,Bind.bind,Option.bind,hk] at hc
  by_cases hf : f < m.length+2
  · have H : some ⟨code ⟨f,hf⟩ true,.stay,none⟩ = some c := by simpa [destination,hf] using hc
    rw [← Option.some.inj H]
    exact ended_code ..
  · simp [destination,hf] at hc

theorem guide_step {m : Table r} {a : Fin (m.length+2)} {s t : TrackGraph.State r (2*(m.length+2))}
    (h : (physical m a).Step s t) (w : List Bool) (hw : atEnd t.1 = true → w=[]) :
    ∃ u : List Bool, (atEnd s.1 = true → u=[]) ∧ guided m a (s,u) (t,w) := by
  have hc' := h
  obtain ⟨j,c,hc,rfl⟩ := hc'
  cases hp : m.get? (pc s.1).val with
  | none => simp [physical,checkedWithEnd,hp,Bind.bind,Option.bind] at hc
  | some p =>
    cases p with
    | «local» q =>
      exact ⟨w,fun he => hw (sticky_end m a h he),guided_local w q hp h⟩
    | request z o f =>
      by_cases he : atEnd s.1 = true
      · have hg : guidance m (s,w) = (2,w) := by simp [guidance,hp,he]
        refine ⟨w,fun h' => hw (sticky_end m a h h'),c,?_,?_⟩
        · simp only [hg]
          simpa [physical,checkedWithEnd,hp,he] using hc
        · simp [hg]
      · have H : j = 0 ∨ j = 1 ∨ j = 2 := by
          have hj := j.isLt
          rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with h|h|h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases H with rfl|rfl|rfl
        · have hg : guidance m (s,false::w) = (0,w) := by simp [guidance,hp,he]
          exact ⟨false::w,fun e => False.elim (he e),c,by simpa only [hg] using hc,by rw [hg]⟩
        · have hg : guidance m (s,true::w) = (1,w) := by simp [guidance,hp,he]
          exact ⟨true::w,fun e => False.elim (he e),c,by simpa only [hg] using hc,by rw [hg]⟩
        · have hw' := hw (eof_step_end hp hc)
          subst w
          have hg : guidance m (s,[]) = (2,[]) := by simp [guidance,hp]
          exact ⟨[],fun _ => rfl,c,by simpa only [hg] using hc,by rw [hg]⟩

theorem reconstruct {m : Table r} {a : Fin (m.length+2)} {s t : TrackGraph.State r (2*(m.length+2))}
    (h : Steps m a s t) : ∃ w, (atEnd s.1 = true → w=[]) ∧ Guided m a (s,w) (t,[]) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],fun _ => rfl,.refl⟩
  | head h _ ih =>
    obtain ⟨w,hw,H⟩ := ih
    obtain ⟨u,hu,G⟩ := guide_step h w hw
    exact ⟨u,hu,Relation.ReflTransGen.head G H⟩

theorem effect_mono {r : ℕ} (a : Effect r) (s : Closed.Store r) (i : Fin r) :
    (s.work i).size ≤ ((a.run s).work i).size := by
  cases a with
  | stay => rfl
  | move h d => exact le_of_eq (Atom.next_size s (.move h d) rfl i).symm
  | write j b =>
    by_cases h : i = j
    · subst j
      rw [Effect.run,Store.work_replace,Tape.put_size]
      cases hs : (s.work i).right with
      | nil => simp [Tape.extend,Tape.size,hs]
      | cons x q => simp [Tape.extend,hs]
    · rw [Effect.run,Store.work_replace_other _ _ _ _ h]

theorem Steps.mono {m : Table r} {a : Fin (m.length+2)} {s t : TrackGraph.State r (2*(m.length+2))}
    (h : Steps m a s t) (i : Fin r) : (s.2.work i).size ≤ (t.2.work i).size := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨_,c,_,rfl⟩ := h
    exact ih.trans (effect_mono c.effect _ i)

end Grid.Register.RSpace.Choice
