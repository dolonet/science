import Grid.LiveProbeRequest

/-! Compose the actual vector-access meter with the outer recognition
controller, including both work-vector modes and all witness modes. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn BudgetRun
variable {d B : ℕ} {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def probeObserve (P : Port F) (b : Engine) (r : Stack B) (s : List Bool) :
    Node X l → Meter (Trace (Machine B))
  | .leaf (.check args f) =>
    let z := requestProbe P args f b ⟨s,0⟩
    let a := z.value
    ⟨⟨(.ret r a.value.1,a.value.2.unread),0,a.value.2.position,0,a.reads⟩,z.reads⟩
  | q => ⟨observeNode P b r s q,0⟩

theorem probeObserve_exact (P : Port F) (b : Engine) (r : Stack B) (s : List Bool) (q : Node X l) :
    (probeObserve P b r s q).value = observeNode P b r s q := by
  cases q with
  | leaf a => cases a <;> simp only [probeObserve,requestProbe_exact,observeNode]
  | _ => rfl

theorem probeObserve_bound (P : Port F) (b : Engine) (r : Stack B) (s : List Bool) (q : Node X l) :
    (probeObserve P b r s q).reads ≤ probeRequestCap P.bits.length := by
  cases q with
  | leaf a =>
    cases a with
    | check args f => exact requestProbe_bound P args f b _
    | _ => exact Nat.zero_le _
  | _ => exact Nat.zero_le _

def probeOuterStep (P : Port F) (b : Engine) (q : Node X l) : Machine B → Meter (Trace (Machine B))
  | (.ret r x,s) => ⟨⟨(resume x r,s),0,0,0,0⟩,0⟩
  | (.enter r,s) =>
    let z := reload P q r
    match z.value with
    | none => ⟨⟨(.ret [] false,s),z.reads,0,0,0⟩,0⟩
    | some p =>
      let y := probeObserve P b r s p
      let a := y.value
      ⟨⟨a.value,z.reads+a.fields,a.witness,a.queries,a.jobs⟩,y.reads⟩

theorem probeOuterStep_exact (P : Port F) (b : Engine) (q : Node X l) (v : Machine B) :
    (probeOuterStep P b q v).value = traceStep P b q v := by
  rcases v with ⟨r|⟨_,_⟩,s⟩
  · simp only [probeOuterStep,traceStep]
    cases (reload P q r).value <;> simp only [probeObserve_exact]
  · rfl

theorem probeOuterStep_bound (P : Port F) (b : Engine) (q : Node X l) (v : Machine B) :
    (probeOuterStep P b q v).reads ≤ probeRequestCap P.bits.length := by
  rcases v with ⟨r|⟨_,_⟩,s⟩
  · simp only [probeOuterStep]
    cases (reload P q r).value with
    | none => exact Nat.zero_le _
    | some p => exact probeObserve_bound P b r s p
  · exact Nat.zero_le _

def probeOuter (P : Port F) (b : Engine) (q : Node X l) :
    ℕ → Meter (Trace (Machine B)) → Meter (Trace (Machine B))
  | 0,v => v
  | t+1,v =>
    let z := probeOuterStep P b q v.value.value
    probeOuter P b q t ⟨v.value.add z.value,v.reads+z.reads⟩

theorem probeOuter_exact (P : Port F) (b : Engine) (q : Node X l) (t : ℕ) (v : Meter (Trace (Machine B))) :
    (probeOuter P b q t v).value = traceTurns P b q t v.value := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih => simp only [probeOuter,traceTurns,ih,probeOuterStep_exact]

theorem probeOuter_bound (P : Port F) (b : Engine) (q : Node X l) (t : ℕ) (v : Meter (Trace (Machine B))) :
    (probeOuter P b q t v).reads ≤ v.reads+t*probeRequestCap P.bits.length := by
  induction t generalizing v with
  | zero => simp [probeOuter]
  | succ t ih =>
    have h := probeOuterStep_bound P b q v.value.value
    rw [probeOuter,Nat.succ_mul t (probeRequestCap P.bits.length)]
    exact (ih _).trans (by dsimp only; omega)

def probeAt (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ) :=
  probeOuter P b (root D b p) t ⟨⟨(.enter [],s),0,0,0,0⟩,0⟩

def probeRecognize (P : Port F) (b : Engine) (p : Program) (s : List Bool) :=
  output (probeAt P b p s (steps P.bits.length (rank p))).value.value.1

theorem probeRecognize_exact (P : Port F) (b : Engine) (p : Program) (s : List Bool) :
    probeRecognize P b p s = run P b p s := by
  simp only [probeRecognize,probeAt,probeOuter_exact,run,traceAt]

def probeCharge (P : Port F) (b : Engine) (p : Program) (s : List Bool) :=
  let M := P.bits.length
  let g := rank p
  let z := probeAt P b p s (steps M g)
  let a := z.value
  steps M g + (a.fields*(2*M)+a.queries) + a.witness +
    a.jobs*(steps M 38 + movement M 38 (g+38)) + z.reads

theorem probeCharge_eq (P : Port F) (b : Engine) (p : Program) (s : List Bool) :
    probeCharge P b p s = charge P b p s + (probeAt P b p s (steps P.bits.length (rank p))).reads := by
  simp only [probeCharge,charge,probeAt,probeOuter_exact,traceAt]

theorem probe_poly (g : ℕ) : HasBound (fun M _ => steps M g*probeRequestCap M) := by
  have h : HasBound (fun M _ => probeCap M) :=
    bound_mul (polyStep 38) (bound_mul (bound_const 2) bound_first)
  exact bound_mul (polyStep g) (bound_add (bound_add bound_first
    (bound_mul bound_first (bound_mul bound_first (bound_add h (bound_const 2))))) h)

theorem probe_cost (p : Program) :
    ∃ C e : ℕ, ∀ {d B : ℕ} {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
      {D : Tape X l} {F : Book D} (P : Port F) (b : Engine) (s : List Bool),
    probeCharge P b p s + certificateLimit P.bits.length (rank p) ≤ C*(P.bits.length+1)^e := by
  obtain ⟨A,i,ha⟩ := Live.polynomial (rank p)
  have hb : HasBound (fun M _ => work M (rank p) + certificateLimit M (rank p)) :=
    ⟨A,i,fun M _ => (ha M).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩
  obtain ⟨C,e,h⟩ := bound_add hb (probe_poly (rank p))
  refine ⟨C,e,?_⟩
  intro d B X l D F P b s
  have hx := probeOuter_bound P b (root D b p) (steps P.bits.length (rank p)) ⟨⟨(.enter [],s),0,0,0,0⟩,0⟩
  rw [zero_add] at hx
  rw [probeCharge_eq,Nat.add_right_comm]
  have hh := Nat.add_le_add (Nat.add_le_add_right (charge_le P b p s)
    (certificateLimit P.bits.length (rank p))) hx
  exact hh.trans (h P.bits.length 0)

end Grid.Physical.Live
