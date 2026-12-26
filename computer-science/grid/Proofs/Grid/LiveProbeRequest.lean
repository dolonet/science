import Grid.LiveProbeVectors

/-! A request bills assignment reads and vector writes alongside its
existing witness-head and nested-call counters. -/
namespace Grid.Physical.Live
open Succinct SuccinctCost Scan Wire Dispatch Fetch SignedHorn
open Grid.ScanDigits (Cursor)
variable {d B : ℕ} {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}

def requestProbe (P : Port F) (r : State X l) (f : Family) (b : Engine) (c : Cursor) :
    Meter (Meter (Bool × Cursor)) :=
  match b with
  | .horn k =>
    let t := (Fetch.limit P r f).val/2
    let v := probeRounds P r f k t (buildVector (fun _ => false),X.card)
    let z := ProbeValue P r f (.final k v.1)
    ⟨⟨(!z.1,c),X.card+t*X.card+1⟩,v.2+z.2⟩
  | .counterexample =>
    let p := prefixRead X.card c []
    let z := ProbeValue P r f (.image p.1)
    ⟨⟨(z.1,p.2),1⟩,p.1.length+z.2⟩
  | .plain | .path => ⟨requestWithHead P r f b c,0⟩

theorem requestProbe_exact (P : Port F) (r : State X l) (f : Family) (b : Engine) (c : Cursor) :
    (requestProbe P r f b c).value = requestWithHead P r f b c := by
  cases b with
  | horn k =>
    simp only [requestProbe,requestWithHead,probeValue_exact]
    rw [probeRounds_value _ _ _ _ _ _ 0]
    change (⟨(!bitOn P r f (.final k (vectorRun P r f k _).value),c),_⟩ : Meter _) = _
    rw [vectorRun_exact,vectors_spec]
  | counterexample => simp only [requestProbe,requestWithHead,probeValue_exact]
  | _ => rfl

def probeRequestCap (M : ℕ) := M + M*(M*(probeCap M+2)) + probeCap M

theorem requestProbe_bound (P : Port F) (r : State X l) (f : Family) (b : Engine) (c : Cursor) :
    (requestProbe P r f b c).reads ≤ probeRequestCap P.bits.length := by
  let M := P.bits.length
  have hB : B ≤ P.bits.length := P.valid.symm ▸ BookTape.bookTape_bound F
  have hc : X.card ≤ M := D.listing.cells.trans hB
  cases b with
  | plain | path => exact Nat.zero_le _
  | horn k =>
    let t := (Fetch.limit P r f).val/2
    let v := probeRounds P r f k t (buildVector (fun _ => false),X.card)
    have hl : (Fetch.limit P r f).val < 2*X.card+1 := (Fetch.limit P r f).isLt
    have ht : t ≤ M := by dsimp [t]; omega
    have hv := probeRounds_bound P r f k t (buildVector (fun _ => false),X.card)
    have hf := probeValue_bound P r f (.final k v.1) (vecCap P v.1)
    change v.2+(ProbeValue P r f (.final k v.1)).2 ≤ probeRequestCap M
    exact Nat.add_le_add (hv.trans (Nat.add_le_add hc
      (Nat.mul_le_mul ht (Nat.mul_le_mul_right _ hc)))) hf
  | counterexample =>
    let p := prefixRead X.card c []
    have hp : p.1.length ≤ M := by
      change (prefixRead X.card c []).1.length ≤ M
      rw [prefixRead_exact,List.reverse_nil,List.nil_append,List.length_take]
      exact (min_le_left ..).trans hc
    have hv := probeValue_bound P r f (.image p.1) hp
    change p.1.length+(ProbeValue P r f (.image p.1)).2 ≤ probeRequestCap M
    exact Nat.add_le_add (hp.trans (Nat.le_add_right ..)) hv

end Grid.Physical.Live
