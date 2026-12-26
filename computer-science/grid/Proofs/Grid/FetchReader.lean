import Grid.FetchScope

/-! Movement and register bounds on the exact directory consumed
by the compiled interpreter. Offsets in the coordinate comparison
are measured from the beginning of the coordinate block. -/
namespace Grid.Physical.Fetch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire Dispatch

theorem block_length (P : Port F) :
    (ScanDigits.inputBits X.card (coords D)).length ≤ P.bits.length := by
  rw [P.valid,BookTape.bookTape,BookTape.tape_layout,List.length_append,List.length_append]
  omega

def queryMoves (M k : ℕ) := 2*M + 2*M*k*M

theorem moves (P : Port F) (a c : Addr X) (h : a.length+c.length ≤ k) :
    ∃ z, BookTape.compareBookInput (d:=d) P.bits a c = some z ∧
      2*P.bits.length + z.moves ≤ queryMoves P.bits.length k := by
  refine ⟨testBits D a c,by rw [P.valid,BookTape.compareBookInput_spec],?_⟩
  have he := block_length P
  rw [ScanDigits.inputBits_length] at he
  apply Nat.add_le_add_left
  apply (ScanDigits.compare_moves X.card (coords D) a c).trans
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) h) (by omega)

def queryBits (M k : ℕ) := (2*k+24)*bitsPerWord M+2*k+5*k.size+8

theorem registers {G : Book E} (hn : ∀ i, 1 ≤ n i) (P : Port G)
    (a c : Addr (screen n)) (h : a.length+c.length ≤ k)
    (u : Fin d) (v : Fin (screen n).card) (j w : ℕ)
    (hj : j ≤ ScanDigits.width (screen n).card) :
    ScanDigits.workspaceBits (N:=(screen n).card) (coords E) a c u v j w ≤
      queryBits P.bits.length k := by
  have hc := ScanDigits.workspaceBits_bound (N:=(screen n).card) (p:=coords E)
    (fun x i => ScanDigits.screen_coordinate_bound hn (E.cell x).property i)
    (ScanDigits.input_dimensions _ _).2.1 a c h u v j w hj
  have hm := Nat.size_le_size ((block_length P).trans
    (by omega : P.bits.length ≤ 4*P.bits.length+7))
  unfold queryBits bitsPerWord
  exact hc.trans (by gcongr)

theorem reachable {P : Port F} {p : Node X l} {r : Stack B}
    {a c : Addr X} (h : bounded k (code P p))
    (hr : (reload P p r).value = some (.leaf (.equal a c))) :
    a.length+c.length ≤ k ∧
    ∃ z, BookTape.compareBookInput (d:=d) P.bits a c = some z ∧
      2*P.bits.length + z.moves ≤ queryMoves P.bits.length k :=
  ⟨reload_short h hr,moves P a c (reload_short h hr)⟩

theorem roots_short (P : Port F) (b : Engine) (p : Program) (r : State X l)
    (f : Family) (a : Job X) :
    bounded (rank p+38) (code P (root D b p)) ∧
      bounded (rank p+38) (code P (command D r f a)) := by
  rw [root,gen_code,command_code]
  exact ⟨compile_short _ _ _ _ (Nat.le_add_right ..),
    lower_short _ ((grade_bound a).trans (Nat.le_add_left ..))⟩

end Grid.Physical.Fetch
