import Grid.RSpacePathReplay

/-! Read/choice controllers do not enlarge any allocated word. This
holds for every reachable prefix, including prefixes that later reject. -/
namespace Grid.Register.RSpace.Choice
open Closed

def Instruction.noExtend : Instruction r → Bool
  | .local p => p.noExtend
  | .request .. => true

theorem checked_size {r n : ℕ} (p : Closed.Instruction r) (s : Closed.Store r) (c : LocalCommand r n)
    (h : p.checked n (TrackGraph.Program.read s) = some c) (hn : p.noExtend = true) (i : Fin r) :
    ((c.effect.run s).work i).size = (s.work i).size := by
  cases p with
  | act op next =>
    simp only [Closed.Instruction.checked] at h
    split at h
    · have he := Option.some.inj h
      rw [← he]
      change (((op.scanned (TrackGraph.Program.read s)).run s).work i).size = _
      rw [show (op.scanned (TrackGraph.Program.read s)).run s = op.next s from Atom.scanned_exact s op]
      exact Atom.next_size s op hn i
    · contradiction
  | jumpIf e yes no =>
    simp only [Closed.Instruction.checked] at h
    split at h <;> split at h <;> try contradiction
    all_goals rw [← Option.some.inj h]; rfl

theorem step_size (m : Table r) (a : Fin (m.length+2)) (h : m.all Instruction.noExtend = true)
    {s t : TrackGraph.State r (2*(m.length+2))} (hs : (physical m a).Step s t) (i : Fin r) :
    (t.2.work i).size = (s.2.work i).size := by
  obtain ⟨j,c,hc,rfl⟩ := hs
  unfold physical checkedWithEnd at hc
  cases hp : m.get? (pc s.1).val with
  | none => simp [hp,Bind.bind,Option.bind] at hc
  | some p =>
    have hp' := (List.all_eq_true.mp h) p (List.get?_mem hp)
    cases p with
    | «local» q =>
      cases hq : q.checked (m.length+2) (TrackGraph.Program.read s.2) with
      | none => simp [hp,hq,Bind.bind,Option.bind] at hc
      | some z =>
        simp only [hp,hq,Bind.bind,Option.bind] at hc
        change some ⟨code z.next (atEnd s.1),z.effect,z.emit⟩ = some c at hc
        rw [← Option.some.inj hc]
        exact checked_size q s.2 z hq hp' i
    | request zero one eof =>
      simp only [hp,Bind.bind,Option.bind] at hc
      split at hc <;> split at hc <;> try contradiction
      all_goals
        have he := Option.some.inj (show some _ = some c from hc)
        rw [← he]
        rfl

theorem reachable_size (m : Table r) (a : Fin (m.length+2)) (h : m.all Instruction.noExtend = true)
    {s t : TrackGraph.State r (2*(m.length+2))} (hs : Steps m a s t) (i : Fin r) :
    (t.2.work i).size = (s.2.work i).size := by
  induction hs with
  | refl => rfl
  | tail _ h' ih => exact (step_size m a h h' i).trans ih

end Grid.Register.RSpace.Choice
