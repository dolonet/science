import Grid.TrackGraphLocal

/-! Erase the finite control and alphabet names to explicit natural
codes. The transition table is a finite enumeration of the choices. -/
namespace Grid.TrackGraph

open GreedyRun.Control (FiniteCode)
open LogGraph (InputSymbol Move headStep inputSymbol)
variable {r q choices : ℕ}

abbrev count (α : Type) [h : FiniteCode α] := h.count
abbrev code (α : Type) [h : FiniteCode α] := h.code

def Action.instruction (a : Action r q) :
    LogGraph.Instruction (count (Control r q)) (count (Letter r)) :=
  ⟨code (Control r q) a.next,code (Letter r) a.write,a.inputMove,a.workMove⟩

def table (P : Program r q choices) (pc : Control r q) (x : InputSymbol) (a : Letter r) :=
  ((none :: List.ofFn (fun k : Fin choices => some k)).filterMap
    (fun c => (micro P pc x a c).map Action.instruction)).toFinset

theorem table_exact (P : Program r q choices) (pc : Control r q) (x : InputSymbol) (a : Letter r)
    (i : LogGraph.Instruction (count (Control r q)) (count (Letter r))) :
    i ∈ table P pc x a ↔ ∃ c v, micro P pc x a c = some v ∧ i = v.instruction := by
  have all (c : Option (Fin choices)) : c ∈ none :: List.ofFn (fun k : Fin choices => some k) := by
    cases c with
    | none => exact List.mem_cons_self ..
    | some k => exact List.mem_cons_of_mem _ ((List.mem_ofFn _ _).mpr ⟨k,rfl⟩)
  simp only [table,List.mem_toFinset,List.mem_filterMap,all,true_and]
  constructor
  · rintro ⟨c,h⟩
    cases H : micro P pc x a c with
    | none => simp [H] at h
    | some v =>
      rw [H] at h
      exact ⟨c,v,H,Option.some.inj h.symm⟩
  · rintro ⟨c,v,h,rfl⟩
    exact ⟨c,by rw [h]; rfl⟩

def machine (P : Program r q choices) (K : ℕ) :
    LogGraph.Machine (count (Control r q)) (count (Letter r)) where
  initial := code _ .boot
  blank := code _ Letter.blank
  accepting := P.accepting.image (fun k => code (Control r q) (.ready k))
  transition pc x a := table P ((code _).symm pc) x ((code _).symm a)
  factor := K+1
  factor_pos := Nat.succ_pos _

abbrev span (K n : ℕ) := (K+1)*LogGraph.logWidth n

structure Picture (r q n W : ℕ) where
  control : Control r q
  inputHead : Fin (n+2)
  workHead : Fin W
  tape : Fin W → Letter r

variable {P : Program r q choices} {K n W : ℕ}

def Picture.encode (p : Picture r q n (span K n)) : LogGraph.Config (machine P K) n :=
  (code _ p.control,p.inputHead,p.workHead,fun j => code _ (p.tape j))

def Picture.decode (p : LogGraph.Config (machine P K) n) : Picture r q n (span K n) :=
  ⟨(code _).symm p.state,p.inputHead,p.workHead,fun j => (code _).symm (p.tape j)⟩

@[simp] theorem Picture.encode_decode (p : LogGraph.Config (machine P K) n) :
    (decode p).encode = p := by
  obtain ⟨a,b,c,d⟩ := p
  simp [decode,encode,LogGraph.Config.state,LogGraph.Config.inputHead,LogGraph.Config.workHead,LogGraph.Config.tape]

@[simp] theorem Picture.decode_encode (p : Picture r q n (span K n)) :
    decode (p.encode (P:=P)) = p := by
  cases p
  simp [decode,encode,LogGraph.Config.state,LogGraph.Config.inputHead,LogGraph.Config.workHead,LogGraph.Config.tape]

abbrev Source (n : ℕ) := Fin n → Bool

def Picture.Step (P : Program r q choices) (x : Source n) (s t : Picture r q n W) : Prop :=
  ∃ c a, micro P s.control (inputSymbol x s.inputHead) (s.tape s.workHead) c = some a ∧
    t.control = a.next ∧ headStep a.inputMove s.inputHead t.inputHead ∧
    headStep a.workMove s.workHead t.workHead ∧ t.tape = Function.update s.tape s.workHead a.write

theorem Picture.step_iff (P : Program r q choices) (x : Source n) (s t : Picture r q n (span K n)) :
    LogGraph.LocalStep (machine P K) x s.encode t.encode ↔ Step P x s t := by
  have ht (w : Letter r) :
      (fun j => code (Letter r) (t.tape j)) = Function.update (fun j => code _ (s.tape j)) s.workHead (code _ w) ↔
        t.tape = Function.update s.tape s.workHead w := by
    constructor <;> intro h <;> funext j
    · apply (code (Letter r)).injective
      have H := congrFun h j
      by_cases hj : j = s.workHead <;> simpa [Function.update,hj] using H
    · have H := congrArg (code (Letter r)) (congrFun h j)
      by_cases hj : j = s.workHead <;> simpa [Function.update,hj] using H
  unfold LogGraph.LocalStep Step
  simp only [encode,machine,LogGraph.Config.state,LogGraph.Config.inputHead,LogGraph.Config.workHead,
    LogGraph.Config.tape,Equiv.symm_apply_apply,table_exact]
  constructor
  · rintro ⟨_,⟨c,a,h,rfl⟩,hp,hi,hw,hh⟩
    exact ⟨c,a,h,(code (Control r q)).injective hp,hi,hw,(ht _).mp hh⟩
  · rintro ⟨c,a,h,hq,hi,hw,hh⟩
    exact ⟨_,⟨c,a,h,rfl⟩,congrArg (code (Control r q)) hq,hi,hw,(ht _).mpr hh⟩

theorem Picture.accept_iff (P : Program r q choices) (p : Picture r q n (span K n)) :
    (p.encode (P:=P)).state ∈ (machine P K).accepting ↔ accepting P p.control := by
  simp only [encode,LogGraph.Config.state,machine,Finset.mem_image,Equiv.apply_eq_iff_eq]
  cases p.control <;> simp [accepting]

def Picture.start (K n : ℕ) : Picture r q n (span K n) :=
  ⟨.boot,0,⟨0,Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)⟩,fun _ => Letter.blank⟩

@[simp] theorem Picture.encode_start (P : Program r q choices) (K n : ℕ) :
    ((start (r:=r) (q:=q) K n).encode (P:=P)) = LogGraph.start (machine P K) n := rfl

theorem exact_picture (P : Program r q choices) (K : ℕ) (x : List Bool) :
    LogGraph.Accepts (machine P K) x.get ↔ ∃ t,
      Relation.ReflTransGen (Picture.Step P x.get) (Picture.start K x.length) t ∧ accepting P t.control := by
  constructor
  · rintro ⟨t,ht,ha⟩
    have hl {u v} (h : LogGraph.LocalStep (machine P K) x.get u v) :
        Picture.Step P x.get (Picture.decode u) (Picture.decode v) := by
      apply (Picture.step_iff P _ _ _).mp
      rwa [Picture.encode_decode,Picture.encode_decode]
    have he := ht.lift Picture.decode (fun _ _ h => hl h)
    rw [← Picture.encode_start P K x.length,Picture.decode_encode] at he
    refine ⟨Picture.decode t,he,(Picture.accept_iff P _).mp ?_⟩
    rwa [Picture.encode_decode]
  · rintro ⟨t,ht,ha⟩
    have he := ht.lift (fun s => s.encode (P:=P)) (fun s t h => (Picture.step_iff P _ s t).mpr h)
    exact ⟨t.encode,he,(Picture.accept_iff P _).mpr ha⟩

end Grid.TrackGraph
