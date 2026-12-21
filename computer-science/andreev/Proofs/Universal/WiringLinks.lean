import UniversalPlan

namespace Andreev.Bit

variable {d s : ℕ}

def laneSlice (S : Lane d → Bool) {h v : ℕ} (ht : h ≤ d) (vt : v < 2^(d-h)) :=
  fun i => S (atLane ht vt i)

def laneTop (S : Lane d → Bool) : Fin (portWidth d) → Bool :=
  fun j => S (Lane.root j)

/-- Each parent determines the sources of both children, including the
downward inversions. Each source position belongs to one pair at its parent. -/
def DownLinks (P : PortNetwork) (S : Lane d → Bool) : Prop :=
  ∀ (h : ℕ) (ht : h+1 ≤ d) (v : ℕ) (vt : v < 2^(d-(h+1))) (b : Bool),
    laneSlice S (Nat.le_of_succ_le ht) (portPath_valid ht vt b) =
      P.toChild h v (laneSlice S ht vt) b

/-- All returns are checked locally against sources or immediate child returns. -/
structure UpLinks (P : PortNetwork) (S R : Lane d → Bool) : Prop where
  leaf : ∀ (v : ℕ) (vt : v < 2^(d-0)) (j : Fin (portWidth 0)),
    laneSlice R (Nat.zero_le d) vt j =
      leafBit (laneSlice S (Nat.zero_le d) vt) j (P.ret 0 v j)
  node : ∀ (h : ℕ) (ht : h+1 ≤ d) (v : ℕ) (vt : v < 2^(d-(h+1)))
      (j : Fin (portWidth (h+1))),
    laneSlice R ht vt j =
      returnBit (portWidth_succ h) (laneSlice S ht vt)
        (fun b i => xor (laneSlice R (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i)
          (P.up h v b i)) j (P.ret (h+1) v j)

structure Wiring (u : RootProgram s) (x : Fin s → Bool) (S R : Lane d → Bool) : Prop where
  down : DownLinks u.graph S
  up : UpLinks u.graph S R
  top : ∀ j, laneTop S j = rootSource (u.read x) u.op (laneTop R) j

def AcceptWiring (u : RootProgram s) (big : 2*s < 2^d) (x : Fin s → Bool)
    (S R : Lane d → Bool) : Prop :=
  Wiring u x S R ∧ laneTop S (rootOutput big) = true ∧
    ∀ a, u.pad a = true → u.read x a = false

#print axioms DownLinks
#print axioms UpLinks
#print axioms Wiring
#print axioms AcceptWiring

end Andreev.Bit
