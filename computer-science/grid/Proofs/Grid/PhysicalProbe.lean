import Grid.PhysicalField

/-! Mask probes generate finite scans of signed cell addresses. The
bound on the size of every query depends only on the written mask. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}

def alt (a : Plan X B i) (b : Plan X B j) : Plan X B (max (i+1) (j+1)+2) :=
  .flip (.both (.flip a) (.flip b))

@[simp] theorem alt_hit (a : Plan X B i) (b : Plan X B j) :
    (alt a b).answer D = true ↔ a.answer D = true ∨ b.answer D = true := by
  simp only [alt,Plan.answer,bnot_true,Bool.and_eq_true]
  tauto

def direction (D : Tape X l) (r : Reg X l) (f : Bool) : Arg X 2 :=
  let v : Arg X 2 := ⟨zval D r,z_length D r⟩
  if f then v else v.neg

@[simp] theorem direction_meaning (D : Tape X l) (r : Reg X l) (f : Bool) :
    denote D (direction D r f).val =
      (if f then r.frame.decode.z else -r.frame.decode.z) := by
  cases f <;> simp [direction,Arg.neg] <;> rfl

def probeGrade (k : ℕ) : Mask → ℕ
  | .window | .field _ _ => k+7
  | .union A C => max (probeGrade k A+1) (probeGrade k C+1)+2
  | .inter A C => max (probeGrade k A) (probeGrade k C)+1
  | .minus A C => max (probeGrade k A) (probeGrade k C+1)+1
  | .move A _ => probeGrade (k+2) A

def probe (F : Book D) (r : Reg X l) :
    {k : ℕ} → Arg X k → (A : Mask) → Plan X B (probeGrade k A)
  | _, x, .window => .flip (scanWindow D (fun y => .flip (eqArg x y)))
  | _, x, .field i s => .flip (scanField F (r.get i) s (fun y => .flip (eqArg x y)))
  | _, x, .union A C => alt (probe F r x A) (probe F r x C)
  | _, x, .inter A C => .both (probe F r x A) (probe F r x C)
  | _, x, .minus A C => .both (probe F r x A) (.flip (probe F r x C))
  | _, x, .move A f => probe F r (x.add (direction D r f).neg) A

variable {E : Tape (screen n) l}

theorem eq_spec (hn : ∀ i, 1 ≤ n i) (x : Arg (screen n) i) (y : Arg (screen n) j) :
    (eqArg x y).answer E = true ↔ denote E x.val = denote E y.val :=
  test_spec E hn _ _

theorem probe_spec (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l)
    (x : Arg (screen n) k) (A : Mask) :
    (probe F r x A).answer E = true ↔ denote E x.val ∈ A.eval r.frame.decode := by
  induction A generalizing k with
  | window =>
    rw [probe,Plan.answer,bnot_true,window_plan E (fun a => .flip (eqArg x a)) (fun y => ¬denote E x.val = y)
      (fun a => (bnot_true _).trans (not_congr (eq_spec hn x a)))]
    simp [Mask.eval,Frame.decode]
  | field i s =>
    rw [probe,Plan.answer,bnot_true,field_plan F (r.get i) s (fun a => .flip (eqArg x a)) (fun y => ¬denote E x.val = y)
      (fun a => (bnot_true _).trans (not_congr (eq_spec hn x a))),get_unpack,register_at]
    cases s <;> simp [Mask.eval,side]
  | union A C a b => rw [probe,alt_hit,Mask.eval,mem_union,a,b]
  | inter A C a b => rw [probe,Plan.answer,Bool.and_eq_true,Mask.eval,mem_inter,a,b]
  | minus A C a b =>
    rw [probe,Plan.answer,Bool.and_eq_true,Plan.answer,bnot_true,Mask.eval,mem_sdiff,a,b]
  | move A f ih =>
    rw [probe,ih,Mask.eval,mem_shift]
    simp [Arg.add,Arg.neg,sub_eq_add_neg]

end Grid.Physical
