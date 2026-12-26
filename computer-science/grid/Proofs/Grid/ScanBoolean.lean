import Grid.ScanSlots

/-! Mask evaluation by nested list scans. Intersection and difference
inspect the left operand once and probe the right operand as needed. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

theorem bnot_true (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> simp

def Reg.zval (r : Reg X l) := (r.z.map vector).getD 0
def Reg.xval (r : Reg X l) := (r.x.map Subtype.val).getD 0

def contains (a : All (Point ι)) (x : Point ι) :=
  existsAt a (fun y => decide (x = y))

theorem contains_hit {a : All (Point ι)} {s : Finset (Point ι)}
    (h : Hits a (· ∈ s)) (x : Point ι) : contains a x = true ↔ x ∈ s := by
  simp [contains,any_hit h]

def window (d : Tape X l) : All (Point ι) :=
  fun p => cellsAll d (fun x => p x.val)

theorem window_hit (d : Tape X l) : Hits (window d) (· ∈ X) := by
  intro p
  simp [window,cells_hit]

def Mask.probe (d : Tape X l) (r : Reg X l) (x : Point ι) : Mask → Bool
  | .window => contains (Scan.window d) x
  | .field i s => contains (fields (r.get i) s) x
  | .union A B => probe d r x A || probe d r x B
  | .inter A B => probe d r x A && probe d r x B
  | .minus A B => probe d r x A && !probe d r x B
  | .move A f => probe d r (x - if f then r.zval else -r.zval) A

theorem probe_hit (d : Tape X l) (r : Reg X l) (x : Point ι) (A : Mask) :
    A.probe d r x = true ↔ x ∈ A.eval r.frame.decode := by
  induction A generalizing x with
  | window => exact contains_hit (window_hit d) x
  | field i s => exact contains_hit (reg_hit r i s) x
  | union A B ha hb => rw [Mask.probe,Bool.or_eq_true,Mask.eval,mem_union,ha,hb]
  | inter A B ha hb => rw [Mask.probe,Bool.and_eq_true,Mask.eval,mem_inter,ha,hb]
  | minus A B ha hb => rw [Mask.probe,Bool.and_eq_true,bnot_true,Mask.eval,mem_sdiff,ha,hb]
  | move A f ha => rw [Mask.probe,Mask.eval,mem_shift,ha]; rfl

def Mask.every (d : Tape X l) (r : Reg X l) (p : Point ι → Bool) : Mask → Bool
  | .window => Scan.window d p
  | .field i s => fields (r.get i) s p
  | .union A B => every d r p A && every d r p B
  | .inter A B => every d r (fun x => !B.probe d r x || p x) A
  | .minus A B => every d r (fun x => B.probe d r x || p x) A
  | .move A f => every d r (fun x => p (x+if f then r.zval else -r.zval)) A

theorem every_hit (d : Tape X l) (r : Reg X l) (p : Point ι → Bool) (A : Mask) :
    A.every d r p = true ↔ ∀ x ∈ A.eval r.frame.decode, p x = true := by
  induction A generalizing p with
  | window => exact window_hit d p
  | field i s => exact reg_hit r i s p
  | union A B ha hb => rw [Mask.every,Mask.eval,Bool.and_eq_true,forall_mem_union,ha,hb]
  | inter A B ha _ =>
    simp only [Mask.every,Mask.eval,ha,probe_hit,mem_inter,and_imp,Bool.or_eq_true,bnot_true,
      or_iff_not_imp_left,not_not]
  | minus A B ha _ =>
    simp only [Mask.every,Mask.eval,ha,probe_hit,mem_sdiff,and_imp,Bool.or_eq_true,
      or_iff_not_imp_left]
  | move A f ha =>
    simp only [Mask.every,Mask.eval,ha,shift,mem_image,forall_exists_index,and_imp,
      forall_apply_eq_imp_iff₂]
    rfl

end Grid.Scan
