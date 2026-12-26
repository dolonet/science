import Grid.TrackGraph
import Grid.TrackGraphDeterministic

/-! If the deterministic source halts, the one-work-tape simulator
also reaches a configuration with no outgoing transition. -/
namespace Grid.PlainRun

open TrackGraph
variable {r q choices : ℕ}

def Stopped {q a n : ℕ} (M : LogGraph.Machine q a) (x : Fin n → Bool) (s : LogGraph.Config M n) :=
  M.transition s.state (LogGraph.inputSymbol x s.inputHead) (s.tape s.workHead) = ∅

theorem Stopped.noStep {q a n : ℕ} {M : LogGraph.Machine q a} {x : Fin n → Bool}
    {s : LogGraph.Config M n} (h : Stopped M x s) : ∀ t, ¬LogGraph.LocalStep M x s t := by
  rintro t ⟨i,hi,-⟩
  rw [h] at hi
  exact Finset.not_mem_empty i hi

def Halts {q a : ℕ} (M : LogGraph.Machine q a) := ∀ x : List Bool,
  ∃ t, Relation.ReflTransGen (LogGraph.LocalStep M x.get) (LogGraph.start M x.length) t ∧ Stopped M x.get t

def Decides (L : Languages.Language) : Prop :=
  ∃ q a, ∃ M : LogGraph.Machine q a,
    Deterministic M ∧ Halts M ∧ ∀ x : List Bool, L x ↔ LogGraph.Accepts M x.get

variable (P : Program r q choices)

def quiet : Program r q choices := {P with accepting := ∅}

@[simp] theorem quiet_micro (c : Control r q) (x : LogGraph.InputSymbol) (a : Letter r)
    (k : Option (Fin choices)) : micro (quiet P) c x a k = micro P c x a k := by
  cases k <;> cases c <;> rfl

theorem quiet_walk {n W steps : ℕ} (x : Source n) {v u : Picture r q n W}
    (h : Walk (quiet P) x steps v u) : Walk P x steps v u := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih =>
    obtain ⟨k,a,ha,g⟩ := h
    exact .cons ⟨k,a,by simpa using ha,g⟩ ih

theorem prepare_walk (x : List Bool) {W : ℕ} (s : State r q) (h : s.2.source.bits = x)
    (hW : 0 < W) (hp : ∀ l, position (s.2.work l) < W) :
    ∃ steps, Walk P x.get steps (readyAt s h hW) (selected s h hW) := by
  obtain ⟨steps,hw⟩ := prepare (quiet P) x s h hW hp (by simp [quiet])
  have hWalk : Walk (quiet P) x.get steps (readyAt s h hW) (selected s h hW) := hw.walk
  exact ⟨steps,quiet_walk P x.get hWalk⟩

variable {P}

theorem track_fits {K : ℕ}
    (H : ∀ x s, P.Reach x s → ∀ i, (s.2.work i).size ≤ K*LogGraph.logWidth x.length)
    {x : List Bool} {s : State r q} (hs : P.Reach x s) (i : Fin r) :
    position (s.2.work i) < span K x.length := by
  have hw := (position_le _).trans (H x s hs i)
  have hp : 0 < LogGraph.logWidth x.length := Nat.succ_pos _
  dsimp only [span]
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem ready_reachable {K : ℕ}
    (H : ∀ x s, P.Reach x s → ∀ i, (s.2.work i).size ≤ K*LogGraph.logWidth x.length)
    {x : List Bool} {s : State r q} (hs : P.Reach x s) (hW : 0 < span K x.length) :
    PhysicalReach P x K (readyAt s (P.reachable_source hs) hW) := by
  induction hs with
  | refl => exact (boot P x K).walk.reach
  | @tail s t hs ht ih =>
    obtain ⟨_,hw⟩ := prepare_walk P x s (P.reachable_source hs) hW (track_fits H hs)
    obtain ⟨k,c,hc,rfl⟩ := ht
    have Hs : P.Reach x (Program.applyCommand s c) := .tail hs ⟨k,c,hc,rfl⟩
    obtain ⟨v,j,hv,htail⟩ := command_tail P x s (P.reachable_source hs) hW c
      (track_fits H hs) (track_fits H Hs)
    have he := (select_exact P x s (P.reachable_source hs) hW v).mpr ⟨k,c,hc,hv⟩
    exact ih.trans (hw.prepend (Walk.cons he htail.walk)).reach

def SourceHalts (P : Program r q choices) :=
  ∀ x, ∃ s, P.Reach x s ∧ ∀ t, ¬P.Step s t

theorem machine_halts {K : ℕ}
    (H : ∀ x s, P.Reach x s → ∀ i, (s.2.work i).size ≤ K*LogGraph.logWidth x.length)
    (hh : SourceHalts P) : Halts (machine P K) := by
  intro x
  obtain ⟨s,hs,hend⟩ := hh x
  let width : 0 < span K x.length := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  let t := selected s (P.reachable_source hs) width
  have reach := ready_reachable H hs width
  obtain ⟨_,hw⟩ := prepare_walk P x s (P.reachable_source hs) width (track_fits H hs)
  have hr : PhysicalReach P x K t := reach.trans hw.reach
  have hg := hr.lift (fun s => s.encode (P:=P)) (fun s t h => (Picture.step_iff P _ s t).mpr h)
  have noCommand (k : Fin choices) : P.transition s.1 (Program.read s.2) k = none := by
    cases hc : P.transition s.1 (Program.read s.2) k with
    | none => rfl
    | some c => exact (hend (Program.applyCommand s c) ⟨k,c,hc,rfl⟩).elim
  refine ⟨t.encode,hg,?_⟩
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro i hi
  simp only [Stopped,Picture.encode,LogGraph.Config.state,LogGraph.Config.inputHead,
    LogGraph.Config.workHead,LogGraph.Config.tape,machine,Equiv.symm_apply_apply] at hi
  obtain ⟨k,a,ha,_⟩ := (table_exact ..).mp hi
  cases k with
  | none => simp [t,selected,view,micro,fixed] at ha
  | some k => simp [t,selected,view,micro,observed_exact,noCommand] at ha

theorem finite_decides (P : Program r q 1) (H : P.LogBound) (hh : SourceHalts P)
    {L : Languages.Language} (h : ∀ x, L x ↔ P.Accepts x) : Decides L := by
  obtain ⟨K,hK⟩ := H
  exact ⟨_,_,machine P K,machine_deterministic P K,machine_halts hK hh,
    fun x => (h x).trans (TrackGraph.exact P K hK x).symm⟩

end Grid.PlainRun
