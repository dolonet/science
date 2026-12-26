import Grid.FixedCheckGeometry

/-! Two loops over cells give every ordered pair, including the
diagonal. Duplicate displacements will be checked for agreement. -/
namespace Grid.FixedCheck
open FiniteProgram BudgetVerify
open FiniteProgram.Realized
variable {α : Type} [Data α]

def allPairs (z : Input) (f : Pair → Bool) :=
  (cells z).all fun i => (cells z).all fun j => f (i,j)
def anyPair (z : Input) (f : Pair → Bool) :=
  (cells z).any fun i => (cells z).any fun j => f (i,j)

variable {z : α → Input} {p : α × Pair → Bool}

theorem pairs_code (hz : Realized z) (hp : Realized p) :
    Realized (fun x => allPairs (z x) (fun u => p (x,u))) := by
  have he : Realized (fun w : (α × ℕ) × ℕ => p (w.1.1,w.1.2,w.2)) :=
    hp.comp (fst.left.pair (fst.right.pair snd))
  exact (cells_code hz).all ((cells_code (hz.comp fst)).all he)

theorem anyPair_code (hz : Realized z) (hp : Realized p) :
    Realized (fun x => anyPair (z x) (fun u => p (x,u))) := by
  have he : Realized (fun w : (α × ℕ) × ℕ => p (w.1.1,w.1.2,w.2)) :=
    hp.comp (fst.left.pair (fst.right.pair snd))
  exact (cells_code hz).any ((cells_code (hz.comp fst)).any he)

theorem same_code {a b : α → Bool} (ha : Realized a) (hb : Realized b) :
    Realized (fun x => a x == b x) := by
  apply (ha.branch hb hb.not).congr
  intro x; cases a x <;> cases b x <;> rfl

def checkSame (z : Input) (a : ℕ) :=
  allPairs z fun p => shift z a p ==
    anyPair z (fun q => shift z a q && delta z q p)

def fits (z : Input) (a : ℕ) (p : Pair) :=
  (cells z).all fun i => !(black z a i || white z a i) ||
    (cells z).any fun j => delta z (j,i) p

theorem agree_code {a : α → ℕ} (hz : Realized z) (ha : Realized a) :
    Realized (fun x => checkSame (z x) (a x)) := by
  let f (t : (α × Pair) × Pair) := shift (z t.1.1) (a t.1.1) t.2 && delta (z t.1.1) t.2 t.1.2
  have h : Realized f := (shift_code (hz.comp fst.left) (ha.comp fst.left) snd).and
    (delta_code (hz.comp fst.left) snd fst.right)
  exact pairs_code hz (same_code (shift_code (hz.comp fst) (ha.comp fst) snd)
    (anyPair_code (hz.comp fst) h))

theorem fits_code {a : α → ℕ} {u : α → Pair}
    (hz : Realized z) (ha : Realized a) (hu : Realized u) :
    Realized (fun x => fits (z x) (a x) (u x)) := by
  have h : Realized (fun t : (α × ℕ) × ℕ => delta (z t.1.1) (t.2,t.1.2) (u t.1.1)) :=
    delta_code (hz.comp fst.left) (snd.pair fst.right) (hu.comp fst.left)
  have hc : Realized (fun t : α × ℕ => black (z t.1) (a t.1) t.2 || white (z t.1) (a t.1) t.2) :=
    (black_code (hz.comp fst) (ha.comp fst) snd).or (white_code (hz.comp fst) (ha.comp fst) snd)
  exact (cells_code hz).all (hc.not.or ((cells_code (hz.comp fst)).any h))

end Grid.FixedCheck
