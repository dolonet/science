import Grid.DirectTargets

/-! A row promise on the bit string itself. Raising a positive
or negative bound inside a case leaves the verifying program fixed. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

open RowBridge RowTransfer DirectoryReduction

def Row (bits : List Bool) (p q w : ℕ) (Y : Prop) : Prop :=
  let a := signedMethod p q
  (∃ (n B : ℕ) (rs : List (Grid.BookTape.RawRow n)), 0 < n ∧ n ≤ B ∧ rs.length ≤ B ∧
    Sized B rs ∧ bits = BookTape.tape B n column rs ∧
    (∀ t ∈ rs, t.1.length ≤ p ∧ t.2.length ≤ q ∧ t.1.length+t.2.length ≤ w)) ∧
  (∀ j, Verdict bits (mode a) (searchAt a j) Y) ∧
    Verdict bits (mode a) (invAt a) Y ∧ Verdict bits (mode a) (dictAt a) Y

theorem row {src : RowBridge.Source} {bits : List Bool} {p q w : ℕ} {Y : Prop}
    (h : Output src p q w Y) (he : bookBits src = some bits) : Row bits p q w Y := by
  obtain ⟨n,B,rs,hs,hn,hb,hr,ht,hw,ha,hi,hd⟩ := h
  have he' := Option.some.inj (he.symm.trans ht)
  rw [he']
  exact ⟨⟨n,B,rs,hn,hb,hr,hs,rfl,hw⟩,fun j => verdict (ha j),verdict hi,verdict hd⟩

theorem produced {src : RowBridge.Source} {p q w : ℕ} {Y : Prop}
    (h : Output src p q w Y) : ∃ bits, bookBits src = some bits ∧ Row bits p q w Y := by
  have h' := h
  obtain ⟨_,_,_,_,_,_,_,he,_⟩ := h'
  exact ⟨_,he,row h he⟩

theorem widen {bits : List Bool} {p q w p' q' w' : ℕ} {Y : Prop}
    (h : Row bits p q w Y) (hp : p ≤ p') (hq : q ≤ q') (hw : w ≤ w')
    (he : signedMethod p' q' = signedMethod p q) : Row bits p' q' w' Y := by
  obtain ⟨⟨n,B,rs,hn,hb,hr,hs,ht,hbds⟩,H⟩ := h
  dsimp only [Row]
  rw [he]
  refine ⟨⟨n,B,rs,hn,hb,hr,hs,ht,fun t ht => ?_⟩,H⟩
  exact ⟨(hbds t ht).1.trans hp,(hbds t ht).2.1.trans hq,(hbds t ht).2.2.trans hw⟩

theorem graph {s a : ℕ} (M : LogGraph.Machine s a) (x : List Bool) :
    ∃ bits, graphBook M x = some bits ∧ Row bits 1 1 2 (LogGraph.Accepts M x.get) :=
  produced (from_graph M x)

theorem circuit {s a r : ℕ} {L : List Bool → Prop}
    (P : TimeCircuit.PolynomialDecider (q:=s) (a:=a) (r:=r) L) (x : List Bool) (k : ℕ) :
    (∃ bits, circuitBook P x true = some bits ∧ Row bits (k+2) 1 3 (L x)) ∧
    (∃ bits, circuitBook P x false = some bits ∧ Row bits 1 (k+2) 3 (L x)) := by
  obtain ⟨z,hz,h⟩ := produced (from_circuit P x true)
  obtain ⟨z',hz',h'⟩ := produced (from_circuit P x false)
  exact ⟨⟨z,hz,widen (p:=2) (q:=1) h (by omega) le_rfl le_rfl rfl⟩,
    ⟨z',hz',widen (p:=1) (q:=2) h' le_rfl (by omega) le_rfl rfl⟩⟩

end Grid.Physical.Direct
