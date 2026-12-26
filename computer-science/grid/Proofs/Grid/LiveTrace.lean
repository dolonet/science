import Grid.LiveLocalBounds

/-! A single pass produces the answer and all outer counters. In
particular, the witness head and the nested call count come from the
same local request that produced the branch answer. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
open Grid.ScanDigits (Cursor)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

structure Trace (α : Type) where
  value : α
  fields : ℕ
  witness : ℕ
  queries : ℕ
  jobs : ℕ

def Trace.add {α : Type} (a z : Trace α) : Trace α :=
  ⟨z.value,a.fields+z.fields,a.witness+z.witness,a.queries+z.queries,a.jobs+z.jobs⟩

def observeNode (P : Port F) (b : Engine) (r : Stack B) (s : List Bool) :
    Node X l → Trace (Machine B)
  | .leaf (.check args f) =>
    let z := requestWithHead P args f b ⟨s,0⟩
    ⟨(.ret r z.value.1,z.value.2.unread),0,z.value.2.position,0,z.reads⟩
  | .leaf (.equal a c) =>
    let test := BookTape.compareBookInput (d:=d) P.bits a c
    let x := (test.map ScanDigits.Comparison.equal).getD false
    ⟨(.ret r x,s),0,0,2*P.bits.length+(test.map ScanDigits.Comparison.moves).getD 0,0⟩
  | q =>
    let z := beginNode P (actionOn P b) r s q
    ⟨z.value,z.reads,0,0,0⟩

theorem observeNode_state (P : Port F) (b : Engine) (r : Stack B) (s : List Bool) (q : Node X l) :
    ((observeNode P b r s q).value,(observeNode P b r s q).fields) =
      ((beginNode P (act P b) r s q).value,(beginNode P (act P b) r s q).reads) := by
  cases q with
  | leaf a =>
    cases a with
    | check args f =>
      have H := (requestWithHead_exact P args f b ⟨s,0⟩).1
      simp only [observeNode,beginNode,act]
      rw [← H]
    | equal a c => rfl
    | bit x => rfl
  | _ => simp only [observeNode,actionOn_eq]

theorem observeNode_bounds (P : Port F) (b : Engine) (r : Stack B) (s : List Bool) (q : Node X l)
    (k : ℕ) (h : bounded k (code P q)) :
    let a := observeNode P b r s q
    a.witness ≤ witnessCap P.bits.length ∧
      a.queries ≤ queryMoves P.bits.length k ∧ a.jobs ≤ jobCap P.bits.length := by
  cases q with
  | leaf a =>
    cases a with
    | check args f =>
      have H := request_counter_bound P args f b ⟨s,0⟩
      exact ⟨by simpa using H.2,Nat.zero_le _,H.1⟩
    | equal a c =>
      obtain ⟨z,he,hc⟩ := moves (k:=k) P a c h
      simp only [observeNode,he]
      exact ⟨Nat.zero_le _,hc,Nat.zero_le _⟩
    | bit x => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | _ => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

def traceStep (P : Port F) (b : Engine) (q : Node X l) : Machine B → Trace (Machine B)
  | (.ret r x,s) => ⟨(resume x r,s),0,0,0,0⟩
  | (.enter r,s) =>
    let z := reload P q r
    match z.value with
    | none => ⟨(.ret [] false,s),z.reads,0,0,0⟩
    | some p =>
      let y := observeNode P b r s p
      ⟨y.value,z.reads+y.fields,y.witness,y.queries,y.jobs⟩

theorem traceStep_state (P : Port F) (b : Engine) (q : Node X l) (v : Machine B) :
    ((traceStep P b q v).value,(traceStep P b q v).fields) =
      ((Fetch.advance P (act P b) q v).value,(Fetch.advance P (act P b) q v).reads) := by
  rcases v with ⟨r|⟨r,x⟩,s⟩
  · simp only [traceStep,Fetch.advance]
    cases (reload P q r).value with
    | none => rfl
    | some p =>
      dsimp only
      have H := observeNode_state P b r s p
      have hv := congrArg Prod.fst H
      have hf := congrArg Prod.snd H
      exact Prod.ext hv (congrArg ((reload P q r).reads+·) hf)
  · rfl

theorem traceStep_bounds (P : Port F) (b : Engine) (q : Node X l) (v : Machine B)
    (k : ℕ) (h : bounded k (code P q)) :
    let a := traceStep P b q v
    a.witness ≤ witnessCap P.bits.length ∧
      a.queries ≤ queryMoves P.bits.length k ∧ a.jobs ≤ jobCap P.bits.length := by
  rcases v with ⟨r|⟨r,x⟩,s⟩
  · simp only [traceStep]
    cases hz : (reload P q r).value with
    | none => exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    | some p => exact observeNode_bounds P b r s p k (reload_short h hz)
  · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

def traceTurns (P : Port F) (b : Engine) (q : Node X l) :
    ℕ → Trace (Machine B) → Trace (Machine B)
  | 0,v => v
  | t+1,v => traceTurns P b q t (v.add (traceStep P b q v.value))

theorem traceTurns_state (P : Port F) (b : Engine) (q : Node X l) (t : ℕ)
    (v : Trace (Machine B)) :
    let a := traceTurns P b q t v
    let old := turns P (act P b) q t v.value v.fields
    (a.value,a.fields) = (old.value,old.reads) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    let z := traceStep P b q v.value
    have H := traceStep_state P b q v.value
    have h₁ := congrArg Prod.fst H
    have h₂ := congrArg Prod.snd H
    dsimp only at h₁ h₂
    rw [traceTurns,turns]
    have HH := ih (v.add z)
    simpa only [Trace.add,z,h₁,h₂] using HH

theorem traceTurns_bounds (P : Port F) (b : Engine) (q : Node X l) (t k : ℕ)
    (h : bounded k (code P q)) (v : Trace (Machine B)) :
    let a := traceTurns P b q t v
    let M := P.bits.length
    a.witness ≤ v.witness+t*witnessCap M ∧
    a.queries ≤ v.queries+t*queryMoves M k ∧ a.jobs ≤ v.jobs+t*jobCap M := by
  induction t generalizing v with
  | zero => simp [traceTurns]
  | succ t ih =>
    let z := traceStep P b q v.value
    obtain ⟨hw,hq,hj⟩ := traceStep_bounds P b q v.value k h
    change z.witness ≤ witnessCap P.bits.length at hw
    change z.queries ≤ queryMoves P.bits.length k at hq
    change z.jobs ≤ jobCap P.bits.length at hj
    obtain ⟨aw,aq,aj⟩ := ih (v.add z)
    dsimp only [Trace.add] at aw aq aj
    simp only [traceTurns,Nat.succ_mul]
    exact ⟨aw.trans (by omega),aq.trans (by omega),aj.trans (by omega)⟩

def traceAt (P : Port F) (b : Engine) (p : Program) (s : List Bool) (t : ℕ) :=
  traceTurns P b (root D b p) t ⟨(.enter [],s),0,0,0,0⟩

def run (P : Port F) (b : Engine) (p : Program) (s : List Bool) :=
  output (traceAt P b p s (steps P.bits.length (rank p))).value.1

theorem run_eq (P : Port F) (b : Engine) (p : Program) (s : List Bool) :
    run P b p s = runTape P b p s := by
  unfold run runTape issue traceAt
  have H := congrArg Prod.fst
    (traceTurns_state P b (root D b p) (steps P.bits.length (rank p)) ⟨(.enter [],s),0,0,0,0⟩)
  exact congrArg (fun x => output x.1) H

end Grid.Physical.Live
