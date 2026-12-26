import Grid.LiveProbeNode

/-! Erasing indexed leaves to Boolean leaves commutes with reloading
addressed commands. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
variable {d B : ℕ} {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def erase (v : Fin X.card → Bool) : Node X l → Node X l
  | .leaf (.check r _) => .leaf (.bit ((r.x.map v).getD false))
  | .leaf a => .leaf a
  | .flip p => .flip (erase v p)
  | .fork a p q => .fork a (erase v p) (erase v q)
  | .many a h p => .many a h (fun j => erase v (p j))
  | .terms a h p => .terms a h (fun j => erase v (p j))
  | .side z s p => .side z s (fun j => erase v (p j))
  | .width u k => .width u k

@[simp] theorem erase_pure (v : Fin X.card → Bool) {i : ℕ} (p : Plan X B i) :
    erase v (purePlan l p) = purePlan l p := by
  induction p <;> simp only [erase,purePlan, *]

@[simp] theorem erase_onField (v : Fin X.card → Bool) (u : Link X l) (s : Side)
    (p : Arg X 3 → Node X l) :
    erase v (onField u s p) = onField u s (fun x => erase v (p x)) := rfl

@[simp] theorem erase_either (v : Fin X.card → Bool) (p q : Node X l) :
    erase v (eitherNode p q) = eitherNode (erase v p) (erase v q) := rfl

@[simp] theorem erase_negIf (v : Fin X.card → Bool) (b : Bool) (p : Node X l) :
    erase v (negIf b p) = negIf b (erase v p) := by cases b <;> rfl

theorem erase_permissible (v : Fin X.card → Bool) (D : Tape X l) (r : State X l) (z : Pair X) :
    erase v (permissible D r z) = permissible D r z := rfl

@[simp] theorem erase_onList (v : Fin X.card → Bool) (D : Tape X l) (r : State X l) (s : Source)
    (p : Link X l → Node X l) :
    erase v (onList D r s p) = onList D r s (fun u => erase v (p u)) := by
  cases s with
  | input => rfl
  | proposed => rfl

@[simp] theorem erase_probeMark (v : Fin X.card → Bool) (D : Tape X l) (r : State X l)
    (f : Family) (read : Probe X l) (x : Arg X 5) :
    erase v (probeMark D r f read x) = probeMark D r f (fun j => erase v (read j)) x := by
  simp only [probeMark,erase,erase_pure]
  rfl

@[simp] theorem erase_probeConstraint (v : Fin X.card → Bool) (r : State X l) (f : Family)
    (p : ProbeQuery X l) (u : Link X l) :
    erase v (probeConstraint r f p u) = probeConstraint r f (fun s x => erase v (p s x)) u := rfl

@[simp] theorem erase_probeTest (v : Fin X.card → Bool) (D : Tape X l) (r : State X l) (f : Family)
    (p : ProbeQuery X l) :
    erase v (probeTest D r f p) = probeTest D r f (fun s x => erase v (p s x)) := by
  simp only [probeTest,erase,erase_onField,erase_onList,erase_probeConstraint]
  rfl

@[simp] theorem erase_probeForce (v : Fin X.card → Bool) (D : Tape X l) (r : State X l) (f : Family)
    (p q : ProbeQuery X l) :
    erase v (probeForce D r f p q) =
      probeForce D r f (fun s x => erase v (p s x)) (fun s x => erase v (q s x)) := by
  simp only [probeForce,probeUnit,erase,erase_onField,erase_onList,erase_probeConstraint]
  rfl

@[simp] theorem erase_probePremise (v : Fin X.card → Bool) (D : Tape X l) (r : State X l) (f : Family)
    (read : Probe X l) (k : Kind) (s : Bool) (x : Arg X 5) :
    erase v (probePremise D r f read k s x) = probePremise D r f (fun j => erase v (read j)) k s x := by
  cases k <;> cases s <;> simp [probePremise,erase] <;> rfl

@[simp] theorem erase_probeFinal (v : Fin X.card → Bool) (D : Tape X l) (r : State X l) (f : Family)
    (read : Probe X l) (k : Kind) (s : Bool) (x : Arg X 5) :
    erase v (probeFinal D r f read k s x) = probeFinal D r f (fun j => erase v (read j)) k s x := by
  cases k <;> cases s <;> simp [probeFinal,erase] <;> rfl

theorem erase_probeUpdate (v : Fin X.card → Bool) (D : Tape X l) (r : State X l) (f : Family)
    (read : Probe X l) (k : Kind) (j : Fin X.card) :
    erase v (probeUpdate D r f k read j) = probeUpdate D r f k (fun j => erase v (read j)) j := by
  have hp : (fun s x => erase v (probePremise D r f read k s x)) =
      probePremise D r f (fun j => erase v (read j)) k := by
    funext s x
    exact erase_probePremise ..
  unfold probeUpdate
  change Node.fork true (erase v (atCell D r f j))
    (erase v (eitherNode (read j) _)) = _
  rw [erase_either,erase_probeForce,hp]
  simp only [atCell,erase_pure]

def probes {X : Finset (Point (Fin d))} : Job X → Bool
  | .propagate .. | .final .. | .image .. => true
  | _ => false

theorem erase_job (v : Fin X.card → Bool) (D : Tape X l) (r : State X l) (f : Family) (a : Job X)
    (h : probes a = true) :
    erase v (jobWith D r f (indexProbe r f) a) = jobWith D r f (valueProbe v) a := by
  have he : (fun j => erase v (indexProbe r f j)) = valueProbe v := rfl
  cases a with
  | propagate k _ j =>
    change erase v (probeUpdate D r f k (indexProbe r f) j) = _
    rw [erase_probeUpdate,he]
    rfl
  | final k _ =>
    rw [jobWith,jobWith,erase_probeTest]
    congr 1
    funext s x
    rw [erase_probeFinal,he]
  | image _ =>
    rw [jobWith,jobWith,erase_probeTest]
    congr 1
    funext s x
    rw [erase_negIf,erase_probeMark,he]
  | active | edge | empty => cases h

theorem erase_child (v : Fin X.card → Bool) (P : Port F) (q : Node X l) (j : Mark B) :
    child P (erase v q) j =
      ⟨(child P q j).value.map (erase v),(child P q j).reads⟩ := by
  cases q with
  | leaf a => cases a <;> cases j <;> rfl
  | _ =>
    cases j <;> first | rfl | (simp only [erase,child]; split <;> try rfl)
    all_goals (simp only [Fetch.branch]; split <;> rfl)

theorem erase_reload (v : Fin X.card → Bool) (P : Port F) (q : Node X l) (s : Stack B) :
    reload P (erase v q) s = ⟨(reload P q s).value.map (erase v),(reload P q s).reads⟩ := by
  induction s with
  | nil => rfl
  | cons a r ih =>
    simp only [reload,ih]
    cases h : (reload P q r).value with
    | none => simp only [Option.map_none,h]; rfl
    | some p => dsimp only [Option.map]; rw [erase_child]; rfl

end Grid.Physical.Live
