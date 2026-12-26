import Grid.PlainRunTape
import Grid.ClosedSpace

/-! Remember the last output bit in the finite program counter. A
compiled script's final counter is the only accepting location. -/
namespace Grid.PlainRun

open Closed TrackGraph
variable {r : ℕ}

def location (p : Code r) (u : Fin (p.length+1)) (b : Bool) :
    Fin (count (Fin (p.length+1) × Bool)) := code _ (u,b)

def capture (p : Code r) : Program r (count (Fin (p.length+1) × Bool)) 1 where
  start := location p p.finiteMachine.start false
  accepting := {location p (Fin.last p.length) true}
  transition k read _ :=
    let (u,b) := (code (Fin (p.length+1) × Bool)).symm k
    (p.finiteMachine.transition u read).map fun c =>
      ⟨location p c.next (c.emit.getD b),c.effect,c.emit⟩

@[simp] theorem capture_transition (p : Code r) (u : Fin (p.length+1)) (b : Bool)
    (read : Head r → Symbol) (k : Fin 1) :
    (capture p).transition (location p u b) read k =
      (p.finiteMachine.transition u read).map (fun c =>
        ⟨location p c.next (c.emit.getD b),c.effect,c.emit⟩) := by
  simp [capture,location]

def capState (p : Code r) (u : Fin (p.length+1)) (b : Bool) (s : Store r) :
    TrackGraph.State r (count (Fin (p.length+1) × Bool)) := (location p u b,s)

def lastBit (old : Bool) (s : List Bool) := s.foldl (fun _ b => b) old

@[simp] theorem lastBit_append (old : Bool) (u v : List Bool) :
    lastBit old (u++v) = lastBit (lastBit old u) v := by simp [lastBit,List.foldl_append]

@[simp] theorem lastBit_event (old : Bool) (b : Option Bool) : lastBit old b.toList = b.getD old := by
  cases b <;> rfl

theorem capture_path (p : Code r) {s t : Closed.State r} {out : List Bool}
    (h : p.compile.Path s out t) (u : Fin (p.length+1)) (hu : u.val = s.pc) (old : Bool) :
    ∃ v : Fin (p.length+1), v.val = t.pc ∧
      Relation.ReflTransGen (capture p).Step (capState p u old s.store) (capState p v (lastBit old out) t.store) := by
  induction h generalizing u old with
  | nil => exact ⟨u,hu,.refl⟩
  | @cons s t z a b he hpath ih =>
    have ht : p.finiteMachine.step u s.store = some (a,t) := by
      rwa [Code.finite_step,show (⟨u.val,s.store⟩ : Closed.State r) = s by cases s; simp_all]
    unfold FiniteMachine.step at ht
    cases hc : p.finiteMachine.transition u (Program.read s.store) with
    | none =>
      change p.finiteMachine.transition u (fun h => (h.get s.store).symbol) = none at hc
      simp [hc] at ht
    | some c =>
      change p.finiteMachine.transition u (fun h => (h.get s.store).symbol) = some c at hc
      rw [hc] at ht
      have he := Option.some.inj ht
      cases he
      have hs : (capture p).Step (capState p u old s.store)
          (capState p c.next (c.emit.getD old) (c.effect.run s.store)) := by
        refine ⟨0,⟨location p c.next (c.emit.getD old),c.effect,c.emit⟩,?_,rfl⟩
        change (capture p).transition (location p u old) (Program.read s.store) 0 = some _
        rw [capture_transition]
        change (p.finiteMachine.transition u (fun h => (h.get s.store).symbol)).map _ = _
        rw [hc]
        rfl
      obtain ⟨v,hv,hr⟩ := ih c.next rfl (c.emit.getD old)
      exact ⟨v,hv,by simpa using hr.head hs⟩

theorem end_stops (p : Code r) (b : Bool) (s : Store r) :
    ∀ t, ¬(capture p).Step (capState p (Fin.last p.length) b s) t := by
  rintro t ⟨k,c,hc,-⟩
  change (capture p).transition (location p (Fin.last p.length) b) (Program.read s) k = some c at hc
  rw [capture_transition] at hc
  have he : p.compile.get? p.length = none := List.get?_eq_none.mpr (by simp [Code.compile])
  simp [Code.finiteMachine,he] at hc

theorem end_reach (p : Code r) (x : List Bool) (b : Bool) (s : Store r)
    (h : p.Eval (Store.start r x) [b] s) :
    (capture p).Reach x (capState p (Fin.last p.length) b s) := by
  obtain ⟨k,hk,hk'⟩ := capture_path p h.compiled p.finiteMachine.start rfl false
  have hK : k = Fin.last p.length := Fin.ext hk
  subst k
  exact hk'

theorem reached_before_end (p : Code r) {x : List Bool} (b : Bool) (s : Store r)
    (h : p.Eval (Store.start r x) [b] s) {t : State r (count (Fin (p.length+1) × Bool))}
    (ht : (capture p).Reach x t) :
    Relation.ReflTransGen (capture p).Step t (capState p (Fin.last p.length) b s) := by
  have hy := end_reach p x b s h
  have hu : Relator.RightUnique (capture p).Step := fun _ _ _ a z => Program.step_deterministic _ a z
  rcases Relation.ReflTransGen.total_of_right_unique hu ht hy with G | G
  · exact G
  · cases (Relation.reflTransGen_iff_eq (end_stops p b s)).mp G
    exact .refl

theorem captures (p : Code r) (x : List Bool) (b : Bool) (s : Store r)
    (h : p.Eval (Store.start r x) [b] s) : (capture p).Accepts x ↔ b = true := by
  constructor
  · rintro ⟨t,ht,ha⟩
    have he : t.1 = location p (Fin.last p.length) true := Finset.mem_singleton.mp ha
    have H := reached_before_end p b s h ht
    have hq : t = capState p (Fin.last p.length) true t.2 := Prod.ext he rfl
    rw [hq] at H
    have e := (Relation.reflTransGen_iff_eq (end_stops p true t.2)).mp H
    have e' := (code (Fin (p.length+1) × Bool)).injective (congrArg Prod.fst e)
    exact congrArg Prod.snd e'
  · rintro rfl
    exact ⟨_,end_reach p x true s h,Finset.mem_singleton_self _⟩

theorem effect_mono (e : Effect r) (s : Store r) (i : Fin r) :
    (s.work i).size ≤ ((e.run s).work i).size := by
  cases e with
  | stay => rfl
  | move h d => exact Atom.size_mono (.move h d) s i
  | write j b =>
    by_cases h : i = j
    · subst j
      change (s.work i).size ≤ ((s.replace i ((s.work i).extend.put b)).work i).size
      rw [Store.work_replace,Tape.put_size]
      simpa [Atom.next] using Atom.size_mono (.extend i) s i
    · change (s.work i).size ≤ ((s.replace j ((s.work j).extend.put b)).work i).size
      rw [Store.work_replace_other s j i _ h]

theorem step_size {q c : ℕ} (p : Program r q c) {s t : TrackGraph.State r q}
    (h : Relation.ReflTransGen p.Step s t) (i : Fin r) :
    (s.2.work i).size ≤ (t.2.work i).size := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih =>
    obtain ⟨_,c,_,rfl⟩ := h
    exact ih.trans (effect_mono c.effect _ i)

end Grid.PlainRun
