import Grid.SignedEmit

/-! An arbitrary order of edge records suffices. Gate and clause numbers
refer to their position in the input. The output tape is write only. -/
namespace Grid.Complexity.Stream
open Finset Guard Row Succinct

abbrev Record := Tag × File

def tape (xs : List Record) :=
  xs.bind (fun a => (code a.1).map (Block.emit a.2))

def charge (xs : List Record) := (xs.map (fun a => work (code a.1))).sum

def fitsInput (N : ℕ) (xs : List Record) := ∀ a ∈ xs, ∀ r, a.2 r ≤ N

def fitsStack (bits : ℕ) (a : Record) :=
  ∀ b ∈ code a.1, ∀ e ∈ b.pos ++ b.neg, e.peak ≤ 34 ∧ e.largest a.2 < 2^bits

theorem space_time {N : ℕ} (hN : 0 < N) {xs : List Record} (h : fitsInput N xs) :
    charge xs ≤ 34 * xs.length ∧ ∀ a ∈ xs, fitsStack (N.size+6) a := by
  constructor
  · clear h
    induction xs with
    | nil => simp [charge]
    | cons a xs ih =>
      have hw := fixed_cost a.1
      simp only [charge,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
      omega
  · intro a ha b hb e he
    obtain ⟨hp,hl,_⟩ := bounded_record hN a.1 a.2 (h a ha) hb he
    rw [pow_add]
    exact ⟨hp,hl.trans_lt (by have := Nat.lt_size_self N; omega)⟩

theorem tape_append (xs ys : List Record) :
    (tape (xs ++ ys)).toFinset = (tape xs).toFinset ∪ (tape ys).toFinset := by
  simp [tape]

theorem tape_map {α : Type} [DecidableEq α] (f : α → Record) (xs : List α) :
    (tape (xs.map f)).toFinset = xs.toFinset.biUnion (fun x => write (f x).1 (f x).2) := by
  ext u
  simp [tape,write,run]

def preamble (m k : ℕ) : List Record :=
  (.start,load m k 0 0 0 0) ::
  (List.range (m+k+2)).map (fun j => (.guard,load m k j 0 0 0))

theorem common_tape (m k : ℕ) : (tape (preamble m k)).toFinset = common m k := by
  unfold preamble
  rw [← List.singleton_append,tape_append,tape_map]
  have he : (List.range (m+k+2)).toFinset = range (m+k+2) := by ext; simp
  simp [tape,common,write,run,he]

theorem preamble_bound {m k N : ℕ} (hn : m+k+2 ≤ N) :
    fitsInput N (preamble m k) ∧ (preamble m k).length = m+k+3 := by
  simp only [preamble,fitsInput,List.mem_cons,List.mem_map,List.mem_range,
    List.length_cons,List.length_map,List.length_range]
  refine ⟨?_,trivial⟩
  rintro a (rfl|⟨j,hj,rfl⟩) r <;> cases r <;> simp [load] <;> omega


variable {m k : ℕ}

def recordsGraph (L : List (Fin m × Fin m)) (a b : Fin m) :=
  preamble m 0 ++ ((Tag.ends,load m 0 0 a.val b.val 0) ::
    L.map (fun e => (Tag.graph,load m 0 0 e.1.val e.2.val 0)))

def gateRecord (p : Bool) (i : Fin m) : Gate m → Record
  | .const false => (.gate (!p) 0,load m 0 i.val 0 0 0)
  | .const true => (.gate (!p) 1,load m 0 i.val 0 0 0)
  | .both a b => (.gate (!p) 2,load m 0 i.val a.val b.val 0)
  | .either a b => (.gate (!p) 3,load m 0 i.val a.val b.val 0)

def recordsCircuit (p : Bool) (C : Circuit m) :=
  preamble m 0 ++ ((Tag.finish (!p),load m 0 0 C.out.val 0 0) ::
    (List.finRange m).map (fun i => gateRecord p i (C.gate i)))

def clauseRecord (j : Fin k) (c : ThreeSAT.Clause m) : Record :=
  (.clause c.1.2 c.2.1.2 c.2.2.2,load m k j.val c.1.1.val c.2.1.1.val c.2.2.1.val)

def recordsFormula (F : ThreeSAT.Formula m k) :=
  preamble m k ++ (List.finRange k).map (fun j => clauseRecord j (F j))

theorem tape_cons (r : Record) (xs : List Record) :
    (tape (r :: xs)).toFinset = write r.1 r.2 ∪ (tape xs).toFinset := by
  simp [tape,write,run]

theorem complete_range (n : ℕ) : (List.finRange n).toFinset = univ := by ext; simp

theorem graph_tape (L : List (Fin m × Fin m)) (a b : Fin m) :
    (tape (recordsGraph L a b)).toFinset = (Guard.guarded (wires L.toFinset a b)).image place := by
  rw [← graph_eq,recordsGraph,tape_append,common_tape,tape_cons,tape_map]
  rfl

theorem circuit_tape (p : Bool) (C : Circuit m) :
    (tape (recordsCircuit p C)).toFinset = (Guard.guarded (gates p C)).image place := by
  rw [← circuit_eq,recordsCircuit,tape_append,common_tape,tape_cons,tape_map,complete_range]
  have h (i : Fin m) (g : Gate m) :
      write (gateRecord p i g).1 (gateRecord p i g).2 = gateOut p i g := by
    cases g with
    | const b => cases b <;> rfl
    | _ => rfl
  simp only [h,circuit]

theorem formula_tape (F : ThreeSAT.Formula m k) :
    (tape (recordsFormula F)).toFinset = (Guard.guarded (clausesQ F)).image place := by
  rw [← clauses_eq,recordsFormula,tape_append,common_tape,tape_map,complete_range]
  rfl


def within (N : ℕ) (xs : List Record) :=
  fitsInput N xs ∧ xs.length ≤ 2*N ∧ charge xs ≤ 68*N ∧
  ∀ a ∈ xs, fitsStack (N.size+6) a

theorem batch {N : ℕ} (h : m+k+2 ≤ N) (xs : List Record)
    (hlen : m+k+3+xs.length ≤ 2*N) (hf : fitsInput N xs) :
    within N (preamble m k ++ xs) := by
  obtain ⟨hp,hl⟩ := preamble_bound h
  have hh : fitsInput N (preamble m k ++ xs) := by
    intro a ha
    exact (List.mem_append.mp ha).elim (hp a) (hf a)
  obtain ⟨hc,hs⟩ := space_time (by omega) hh
  rw [List.length_append,hl] at hc
  exact ⟨hh,by rwa [List.length_append,hl],by omega,hs⟩

theorem graph_space (L : List (Fin m × Fin m)) (a b : Fin m) :
    within (m+L.length+4) (recordsGraph L a b) := by
  refine batch (by omega) _ (by simp; omega) ?_
  intro u hu r
  rcases List.mem_cons.mp hu with rfl|hu
  · cases r <;> simp [load] <;> omega
  · obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp hu
    cases r <;> simp [load] <;> omega

theorem circuit_space (p : Bool) (C : Circuit m) :
    within (m+4) (recordsCircuit p C) := by
  refine batch (by omega) _ (by simp; omega) ?_
  intro u hu r
  rcases List.mem_cons.mp hu with rfl|hu
  · cases r <;> simp [load]; omega
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    cases C.gate i with
    | const b => cases b <;> cases r <;> simp [gateRecord,load] <;> omega
    | both _ _ | either _ _ => cases r <;> simp [gateRecord,load] <;> omega

theorem formula_space (F : ThreeSAT.Formula m k) :
    within (m+k+4) (recordsFormula F) := by
  refine batch (by omega) _ (by simp; omega) ?_
  intro u hu r
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
  cases r <;> simp [clauseRecord,load] <;> omega

end Grid.Complexity.Stream
