import Grid.HornFinal

/-! Charges for the addressed propagation algorithm. A reference scan
has the same cost as in a local path check. Reading one selected bit
can additionally take a full traversal of the previous vector. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
open SignedHorn Implication
open Isolation (Term)

def vectorCharge (D : Tape X l) (p : Plan X B i) :=
  effort D p + p.nodes * (X.card+1)

def vectorBound (D : Tape X l) :=
  (B+4)^38 * (1 + 3*B^2) + (B+4)^38 * (2*d*38*tapeSize D) + (B+4)^38 * (B+1)

theorem vector_bound (D : Tape X l) (p : Plan X B i) (hi : i ≤ 38) :
    vectorCharge D p ≤ vectorBound D := by
  have hn := (nodes_le p).trans (Nat.pow_le_pow_right (by omega) hi)
  have he := (moves_le_nodes D p hi).trans (Nat.mul_le_mul_right _ hn)
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hn) he)
    (Nat.mul_le_mul hn (Nat.succ_le_succ D.listing.cells))

def roundCharge (F : Book D) (r : Reg X l) (f : Family) (kind : Kind)
    (v : Vec X) :=
  ∑ j : Fin X.card, (1 + vectorCharge D (update F r f kind v j))

theorem round_charge (F : Book D) (r : Reg X l) (f : Family) (kind : Kind)
    (v : Vec X) : roundCharge F r f kind v ≤ B * (1 + vectorBound D) := by
  have hh := Finset.sum_le_card_nsmul (univ : Finset (Fin X.card))
    (fun j => 1 + vectorCharge D (update F r f kind v j)) (1 + vectorBound D)
    (fun j _ => Nat.add_le_add_left (vector_bound _ _ le_rfl) _)
  rw [card_univ,Fintype.card_fin,smul_eq_mul] at hh
  exact hh.trans (Nat.mul_le_mul_right _ D.listing.cells)

def roundRun (F : Book D) (r : Reg X l) (f : Family) (kind : Kind) : ℕ → Vec X × ℕ
  | 0 => (fill (fun _ => false),X.card)
  | m+1 =>
    let prev := roundRun F r f kind m
    (fill (fun j => (update F r f kind prev.1 j).answer D),
      prev.2 + roundCharge F r f kind prev.1)

theorem round_run (F : Book D) (r : Reg X l) (f : Family) (kind : Kind) (m : ℕ) :
    (roundRun F r f kind m).1 = iterate F r f kind m ∧
    (roundRun F r f kind m).2 ≤ B + m * (B * (1 + vectorBound D)) := by
  induction m with
  | zero => exact ⟨rfl,by simpa [roundRun] using D.listing.cells⟩
  | succ m ih =>
    rw [roundRun,iterate,Nat.succ_mul,← add_assoc]
    exact ⟨by simp only [ih.1],Nat.add_le_add ih.2 (round_charge ..)⟩

def initialCharge (F : Book D) (r : Reg X l) (f : Family) :=
  ∑ j : Fin X.card, (1 + vectorCharge D (startAt F r f j))

def hornRun (F : Book D) (r : Reg X l) (f : Family) (kind : Kind) :=
  let v := roundRun F r f kind (rounds F r f)
  let a := noClause F r f (finalCheck F r f v.1 kind)
  (a.answer D,initialCharge F r f + v.2 + vectorCharge D a)

def hornBound (D : Tape X l) :=
  B * (1 + vectorBound D) + (B + B * (B * (1 + vectorBound D))) + vectorBound D

theorem horn_spec {E : Tape (screen n) l} (hn : ∀ i, 1 ≤ n i)
    (F : Book E) (r : Reg (screen n) l) (f : Family) (kind : Kind) :
    (hornRun F r f kind).1 = decideSat kind (domain r.frame f) (constraints r.frame f) ∧
      (hornRun F r f kind).2 ≤ hornBound E := by
  obtain ⟨he,hc⟩ := round_run F r f kind (rounds F r f)
  constructor
  · rw [← result_eq hn F]
    simp only [hornRun,result,he]
  · have hh := Finset.sum_le_card_nsmul (univ : Finset (Fin (screen n).card))
      (fun j => 1 + vectorCharge E (startAt F r f j)) (1 + vectorBound E)
      (fun j _ => Nat.add_le_add_left (vector_bound _ _ (by decide)) _)
    rw [card_univ,Fintype.card_fin,smul_eq_mul] at hh
    have hr : rounds F r f ≤ B := by
      rw [rounds_eq hn]
      exact (card_le_card (domain_sub ..)).trans E.listing.cells
    dsimp only [hornRun,hornBound]
    exact Nat.add_le_add (Nat.add_le_add (hh.trans (Nat.mul_le_mul_right _ E.listing.cells))
      (hc.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _))) (vector_bound _ _ (by decide))

end Grid.Physical
