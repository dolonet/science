import Grid.LiveProbeErase
import Grid.LiveTargets

/-! A nested turn measures each actual vector seek and rewind.
Reading a bit and charging its movement share the same cursor scan. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
variable {d B : ℕ} {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

structure ProbeState (B : ℕ) where
  state : Machine B
  fields : ℕ
  vector : ℕ

def beginProbe (P : Port F) (bits : List Bool) (r : Stack B) (s : List Bool) :
    Node X l → ProbeState B
  | .leaf (.check u _) =>
    let a := (u.x.map (fun j => peek bits j.val)).getD (false,0)
    ⟨(.ret r a.1,s),0,a.2⟩
  | q =>
    let z := beginNode P (operation P .plain) r s q
    ⟨z.value,z.reads,0⟩

def valueAt (X : Finset (Point (Fin d))) (bits : List Bool) (j : Fin X.card) :=
  (bits.get? j.val).getD false

theorem beginProbe_exact (P : Port F) (bits : List Bool) (r : Stack B) (s : List Bool)
    (q : Node X l) :
    ((beginProbe P bits r s q).state,(beginProbe P bits r s q).fields) =
      ((beginNode P (operation P .plain) r s (erase (valueAt X bits) q)).value,
        (beginNode P (operation P .plain) r s (erase (valueAt X bits) q)).reads) := by
  cases q with
  | leaf a =>
    cases a with
    | check u f =>
      simp only [beginProbe,erase,beginNode,operation,ReaderStep.bit]
      cases u.x <;> simp [valueAt,peek_val]
    | _ => rfl
  | _ => rfl

theorem beginProbe_bound (P : Port F) (bits : List Bool) (r : Stack B) (s : List Bool)
    (q : Node X l) : (beginProbe P bits r s q).vector ≤ 2*bits.length := by
  cases q with
  | leaf a =>
    cases a with
    | check u f =>
      simp only [beginProbe]
      cases u.x with
      | none => exact Nat.zero_le _
      | some j => exact peek_moves bits j.val
    | _ => exact Nat.zero_le _
  | _ => exact Nat.zero_le _

def probeStep (P : Port F) (bits : List Bool) (q : Node X l) : Machine B → ProbeState B
  | (.ret r x,s) => ⟨(resume x r,s),0,0⟩
  | (.enter r,s) =>
    let z := reload P q r
    match z.value with
    | none => ⟨(.ret [] false,s),z.reads,0⟩
    | some p =>
      let a := beginProbe P bits r s p
      ⟨a.state,z.reads+a.fields,a.vector⟩

theorem probeStep_exact (P : Port F) (bits : List Bool) (q : Node X l) (v : Machine B) :
    ((probeStep P bits q v).state,(probeStep P bits q v).fields) =
      ((Fetch.advance P (operation P .plain) (erase (valueAt X bits) q) v).value,
        (Fetch.advance P (operation P .plain) (erase (valueAt X bits) q) v).reads) := by
  rcases v with ⟨r|⟨r,x⟩,s⟩
  · simp only [probeStep,Fetch.advance,erase_reload]
    cases (reload P q r).value with
    | none => rfl
    | some p =>
      have H := beginProbe_exact P bits r s p
      have H₁ := congrArg Prod.fst H
      have H₂ := congrArg Prod.snd H
      dsimp only at H₁ H₂
      dsimp only [Option.map]
      rw [H₁,H₂]
  · rfl

theorem probeStep_bound (P : Port F) (bits : List Bool) (q : Node X l) (v : Machine B) :
    (probeStep P bits q v).vector ≤ 2*bits.length := by
  rcases v with ⟨r|⟨_,_⟩,s⟩
  · simp only [probeStep]
    cases (reload P q r).value with
    | none => exact Nat.zero_le _
    | some p => exact beginProbe_bound P bits r s p
  · exact Nat.zero_le _

def probeTurns (P : Port F) (bits : List Bool) (q : Node X l) : ℕ → ProbeState B → ProbeState B
  | 0,v => v
  | t+1,v =>
    let a := probeStep P bits q v.state
    probeTurns P bits q t ⟨a.state,v.fields+a.fields,v.vector+a.vector⟩

theorem probeTurns_exact (P : Port F) (bits : List Bool) (q : Node X l) (t : ℕ) (v : ProbeState B) :
    let a := probeTurns P bits q t v
    let b := turns P (operation P .plain) (erase (valueAt X bits) q) t v.state v.fields
    (a.state,a.fields) = (b.value,b.reads) := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    have H := probeStep_exact P bits q v.state
    have H₁ := congrArg Prod.fst H
    have H₂ := congrArg Prod.snd H
    dsimp only at H₁ H₂
    rw [probeTurns,turns]
    simpa only [H₁,H₂] using ih ⟨(probeStep P bits q v.state).state,
      v.fields+(probeStep P bits q v.state).fields,v.vector+(probeStep P bits q v.state).vector⟩

theorem probeTurns_bound (P : Port F) (bits : List Bool) (q : Node X l) (t : ℕ) (v : ProbeState B) :
    (probeTurns P bits q t v).vector ≤ v.vector+t*(2*bits.length) := by
  induction t generalizing v with
  | zero => simp [probeTurns]
  | succ t ih =>
    have h := probeStep_bound P bits q v.state
    rw [probeTurns,Nat.succ_mul t (2*bits.length)]
    exact (ih _).trans (by dsimp only; omega)

def probeRun (P : Port F) (r : State X l) (f : Family) (a : Job X) (t : ℕ) :=
  if probes a then
    probeTurns P (queryBitsOf a) (jobWith D r f (indexProbe r f) a) t ⟨(.enter [],[]),0,0⟩
  else
    let z := turns P (operation P .plain) (command D r f a) t (.enter [],[]) 0
    ⟨z.value,z.reads,0⟩

theorem probeRun_exact (P : Port F) (r : State X l) (f : Family) (a : Job X) (t : ℕ) :
    let z := probeRun P r f a t
    let old := turns P (operation P .plain) (command D r f a) t (.enter [],[]) 0
    (z.state,z.fields) = (old.value,old.reads) := by
  simp only [probeRun]
  split
  · rename_i h
    have H := probeTurns_exact P (queryBitsOf a) (jobWith D r f (indexProbe r f) a) t
      ⟨(.enter [],[]),0,0⟩
    dsimp only at H
    rw [erase_job _ _ _ _ _ h] at H
    have hv : valueAt X (queryBitsOf a) =
        (fun j => ((queryBitsOf a).get? j.val).getD false) := rfl
    rw [hv,jobWith_value] at H
    exact H
  · rfl

theorem probeRun_bound (P : Port F) (r : State X l) (f : Family) (a : Job X) (t : ℕ) :
    (probeRun P r f a t).vector ≤ t*(2*(queryBitsOf a).length) := by
  simp only [probeRun]
  split
  · exact (probeTurns_bound P (queryBitsOf a) (jobWith D r f (indexProbe r f) a) t
      ⟨(.enter [],[]),0,0⟩).trans_eq (Nat.zero_add _)
  · exact Nat.zero_le _

end Grid.Physical.Live
