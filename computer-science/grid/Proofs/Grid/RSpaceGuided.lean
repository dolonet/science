import Grid.RSpacePathReplay

/-! Read back a physical path under a specified witness. The guidance
selects a request transition, not an ordinary instruction. The witness
itself is external and never appears in the physical work store. -/
namespace Grid.Register.RSpace.Choice
open Closed

abbrev GuidedState (r n : ℕ) := TrackGraph.State r (2*(n+2)) × List Bool

def guidance (m : Table r) (s : GuidedState r m.length) : Fin 3 × List Bool :=
  match m.get? (pc s.1.1).val with
  | some (.request ..) => if atEnd s.1.1 then (2,s.2) else
    match s.2 with | [] => (2,[]) | false::w => (0,w) | true::w => (1,w)
  | _ => (0,s.2)

def guided (m : Table r) (a : Fin (m.length+2)) (s t : GuidedState r m.length) : Prop :=
  ∃ c, (physical m a).transition s.1.1 (TrackGraph.Program.read s.1.2) (guidance m s).1 = some c ∧
    t = (TrackGraph.Program.applyCommand s.1 c,(guidance m s).2)

abbrev Guided (m : Table r) (a : Fin (m.length+2)) := Relation.ReflTransGen (guided m a)

theorem guided_deterministic {m : Table r} {a : Fin (m.length+2)} {s t u : GuidedState r m.length}
    (ht : guided m a s t) (hu : guided m a s u) : t = u := by
  obtain ⟨c,hc,rfl⟩ := ht
  obtain ⟨d,hd,rfl⟩ := hu
  rw [hc] at hd
  rw [Option.some.inj hd]

theorem guided_forget {m : Table r} {a : Fin (m.length+2)} {s t : GuidedState r m.length}
    (h : guided m a s t) : (physical m a).Step s.1 t.1 := by
  obtain ⟨c,hc,rfl⟩ := h
  exact ⟨_,c,hc,rfl⟩

theorem Guided.erase {m : Table r} {a : Fin (m.length+2)} {s t : GuidedState r m.length}
    (h : Guided m a s t) : Steps m a s.1 t.1 := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih (guided_forget h)

theorem guided_local {m : Table r} {a : Fin (m.length+2)} {s t : TrackGraph.State r (2*(m.length+2))}
    (w : List Bool) (q : Closed.Instruction r) (hq : m.get? (pc s.1).val = some (.local q))
    (h : (physical m a).Step s t) : guided m a (s,w) (t,w) := by
  obtain ⟨j,c,hc,rfl⟩ := h
  have hg : guidance m (s,w) = (0,w) := by simp [guidance,hq]
  refine ⟨c,?_,?_⟩
  · simp only [hg]
    simpa [physical,checkedWithEnd,hq] using hc
  · simp [hg]

theorem guided_bit (m : Table r) (a : Fin (m.length+2)) (s : Closed.Store r)
    (p : Fin (m.length+2)) (z o f : ℕ) (H : m.get? p.val = some (.request z o f))
    (b : Bool) (w : List Bool) (hb : (if b then o else z) < m.length+2) :
    guided m a ((code p false,s),b::w) ((code ⟨if b then o else z,hb⟩ false,s),w) := by
  cases b with
  | false =>
    have hb' : z < m.length+2 := hb
    refine ⟨⟨code ⟨z,hb'⟩ false,.stay,none⟩,?_,?_⟩ <;>
      simp [physical,guidance,checkedWithEnd,H,destination,hb',TrackGraph.Program.applyCommand,Effect.run]
  | true =>
    have hb' : o < m.length+2 := hb
    refine ⟨⟨code ⟨o,hb'⟩ false,.stay,none⟩,?_,?_⟩ <;>
      simp [physical,guidance,checkedWithEnd,H,destination,hb',TrackGraph.Program.applyCommand,Effect.run]

theorem guided_eof (m : Table r) (a : Fin (m.length+2)) (s : Closed.Store r)
    (p : Fin (m.length+2)) (z o f : ℕ) (H : m.get? p.val = some (.request z o f))
    (b : Bool) (hf : f < m.length+2) :
    guided m a ((code p b,s),[]) ((code ⟨f,hf⟩ true,s),[]) := by
  refine ⟨⟨code ⟨f,hf⟩ true,.stay,none⟩,?_,?_⟩ <;>
    simp [physical,guidance,checkedWithEnd,H,destination,hf,TrackGraph.Program.applyCommand,Effect.run]

end Grid.Register.RSpace.Choice
