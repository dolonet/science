import Grid.LiveProbeRun

/-! A propagation pass keeps one previous vector, one accumulating
output vector and a single cumulative charge. It does not keep a
list of the individual lookup meters. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
variable {d B : ℕ} {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def ProbeValue (P : Port F) (r : State X l) (f : Family) (a : Job X) : Bool × ℕ :=
  let z := probeRun P r f a (steps P.bits.length 38)
  (output z.state.1,z.vector)

theorem probeValue_exact (P : Port F) (r : State X l) (f : Family) (a : Job X) :
    (ProbeValue P r f a).1 = bitOn P r f a := by
  unfold ProbeValue bitOn performOn
  rw [commandOn_eq]
  unfold issue
  generalize steps P.bits.length 38 = t
  have h : (probeRun P r f a t).state =
      (turns P (operation P .plain) (command D r f a) t (.enter [],[]) 0).value :=
    congrArg Prod.fst (probeRun_exact P r f a t)
  exact congrArg (fun z : Machine B => output z.1) h

def probeCap (M : ℕ) := steps M 38 * (2*M)

theorem probeValue_bound (P : Port F) (r : State X l) (f : Family) (a : Job X)
    (h : (queryBitsOf a).length ≤ P.bits.length) :
    (ProbeValue P r f a).2 ≤ probeCap P.bits.length :=
  (probeRun_bound P r f a _).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h))

theorem vecCap (P : Port F) (v : Vec X) : v.val.length ≤ P.bits.length :=
  v.property.trans_le (D.listing.cells.trans (P.valid.symm ▸ BookTape.bookTape_bound F))

def packProbes {m : ℕ} (p : Fin m → Bool × ℕ) : List Bool × ℕ :=
  let z := Grid.TimeCircuit.forGates (fun s i => let a := p i; (a.1::s.1,s.2+a.2)) ([],0)
  (z.1.reverse,z.2)

private theorem fold_meter {α : Type} (ls : List α) (p : α → Bool × ℕ) (s : List Bool × ℕ) :
    (ls.foldl (fun s i => let a := p i; (a.1::s.1,s.2+a.2)) s).1 =
      ls.foldl (fun a i => (p i).1::a) s.1 := by
  induction ls generalizing s with
  | nil => rfl
  | cons a _ ih => exact ih _

theorem packProbes_value {m : ℕ} (p : Fin m → Bool × ℕ) :
    (packProbes p).1 = buildVectorBits (fun j => (p j).1) := by
  rw [packProbes,buildVectorBits,Grid.TimeCircuit.forGates_spec,Grid.TimeCircuit.forGates_spec]
  exact congrArg List.reverse (fold_meter _ p ([],0))

private theorem fold_meter_bound {α : Type} (ls : List α) (p : α → Bool × ℕ)
    (s : List Bool × ℕ) (k : ℕ) (h : ∀ i, (p i).2 ≤ k) :
    (ls.foldl (fun s i => let a := p i; (a.1::s.1,s.2+a.2)) s).2 ≤ s.2+ls.length*k := by
  induction ls generalizing s with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons,List.length_cons,Nat.succ_mul]
    have he := h a
    exact (ih _).trans (by dsimp only; omega)

theorem packProbes_bound {m : ℕ} (p : Fin m → Bool × ℕ) (k : ℕ) (h : ∀ j, (p j).2 ≤ k) :
    (packProbes p).2 ≤ m*k := by
  rw [packProbes,Grid.TimeCircuit.forGates_spec]
  simpa only [List.length_finRange,zero_add] using fold_meter_bound (List.finRange m) p ([],0) k h

def probeVector (P : Port F) (r : State X l) (f : Family) (k : Kind) (v : Vec X) : Vec X × ℕ :=
  let p := fun j => ProbeValue P r f (.propagate k v j)
  let a := packProbes p
  (⟨a.1,by rw [packProbes_value,buildVectorBits_eq,List.length_ofFn]⟩,a.2+2*X.card)

theorem probeVector_value (P : Port F) (r : State X l) (f : Family) (k : Kind) (v : Vec X) :
    (probeVector P r f k v).1 = buildVector (fun j => bitOn P r f (.propagate k v j)) := by
  apply Subtype.ext
  simp only [probeVector,packProbes_value,probeValue_exact,buildVector]

theorem probeVector_bound (P : Port F) (r : State X l) (f : Family) (k : Kind) (v : Vec X) :
    (probeVector P r f k v).2 ≤ X.card*(probeCap P.bits.length+2) := by
  have H := packProbes_bound (fun j => ProbeValue P r f (.propagate k v j)) (probeCap P.bits.length)
    (fun j => probeValue_bound P r f (.propagate k v j) (vecCap P v))
  change (packProbes (fun j => ProbeValue P r f (.propagate k v j))).2+2*X.card ≤ _
  rw [Nat.mul_add,Nat.mul_comm X.card 2]
  exact Nat.add_le_add_right H _

def probeRounds (P : Port F) (r : State X l) (f : Family) (k : Kind) :
    ℕ → Vec X × ℕ → Vec X × ℕ
  | 0,v => v
  | m+1,v =>
    let next := probeVector P r f k v.1
    probeRounds P r f k m (next.1,v.2+next.2)

theorem probeRounds_value (P : Port F) (r : State X l) (f : Family) (k : Kind)
    (m : ℕ) (v : Vec X × ℕ) (t : ℕ) :
    (probeRounds P r f k m v).1 = (vectorRounds P r f k m ⟨v.1,t⟩).value := by
  induction m generalizing v t with
  | zero => rfl
  | succ m ih =>
    simp only [probeRounds,vectorRounds,vectorStep]
    rw [ih _ (t+X.card),probeVector_value]

theorem probeRounds_bound (P : Port F) (r : State X l) (f : Family) (k : Kind)
    (m : ℕ) (v : Vec X × ℕ) :
    (probeRounds P r f k m v).2 ≤ v.2+m*(X.card*(probeCap P.bits.length+2)) := by
  induction m generalizing v with
  | zero => simp [probeRounds]
  | succ m ih =>
    have h := probeVector_bound P r f k v.1
    rw [probeRounds,Nat.succ_mul m (X.card*(probeCap P.bits.length+2))]
    exact (ih _).trans (by dsimp only; omega)

end Grid.Physical.Live
