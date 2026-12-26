import Grid.DirectMap

/-! Loop controls at the raw bit interface. All loop bounds are
obtained from the header and from individual signed list lengths. -/
namespace Grid.Physical.Direct
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
open Dispatch (Tree)
variable {d B m t i j k : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {F : Book D}
variable {E : Tape (screen n) l}

def join (p q : Code B m t) := Tree.flip (.fork true (.flip p) (.flip q))

def field (A : Input B d m t) (u : Link m t) (s : Side)
    (p : Arg m → Code B m t) : Code B m t :=
  let z := origin u s
  .many .all (A.bound z s) fun j => p (point (A.addr z s j) ++ extra u)

theorem field_code (P : Wire.Port F) (z : Wire.Link X l) (s : Side)
    (p : Arg X.card → Code B X.card l.length) (q : Physical.Arg X 3 → Plan X B i)
    (h : ∀ x : Physical.Arg X 3, p x.val = coded (q x) l) :
    field (feed P) (eraseRow z) s p = coded (Wire.field P z s q) l := by
  rw [field,origin_eq,extra_eq,Wire.field,Wire.each]
  generalize Wire.originAt z s = a
  cases a with
  | none =>
    apply congrArg (Tree.many .all ((feed P).bound none s))
    funext j
    exact False.elim (Nat.not_lt_zero _ j.isLt)
  | some a =>
    apply congrArg (Tree.many .all ((feed P).bound (some a.val) s))
    funext j
    exact h ((cellArg (Wire.address P (some a) s j)).add (Wire.extra z))

def raw (A : Input B d m t) (f : Fold) (p : Fin t → Code B m t) : Code B m t :=
  .many f A.terms fun i => if rowOK A i then p i else .leaf (.bit (ReaderStep.every f))

theorem raw_code (P : Wire.Port F) (f : Fold) (p : Fin l.length → Code B X.card l.length)
    (q : RawIndex l → Dispatch.Code X l)
    (h : ∀ j, p j.val = relabel token (q j)) :
    raw (feed P) f p = relabel token (Dispatch.raw P f q) := by
  rw [raw,Dispatch.raw,relabel]
  congr 1
  funext j
  rw [rowOK_eq]
  by_cases hv : Wire.validTerm P j = true
  · rw [if_pos hv,dif_pos hv]; exact h ⟨j,(keep_eq F j).symm.trans ((Wire.valid_eq P j).symm.trans hv)⟩
  · rw [if_neg hv,dif_neg hv]; rfl

theorem raw_plan (P : Wire.Port F) (p : Fin l.length → Code B X.card l.length)
    (q : RawIndex l → Plan X B i) (h : ∀ j, p j.val = coded (q j) l) :
    raw (feed P) .all p = coded (Wire.rawScan P q) l := by
  rw [raw,coded,Wire.rawScan,Dispatch.lower,relabel]
  congr 1
  funext j
  rw [rowOK_eq]
  by_cases hv : Wire.validTerm P j = true
  · rw [if_pos hv,dif_pos hv,Dispatch.lower]; exact h ⟨j,(keep_eq F j).symm.trans ((Wire.valid_eq P j).symm.trans hv)⟩
  · rw [if_neg hv,dif_neg hv]; rfl

def matchAt (A : Input B d m t) (u v : Link m t) (s : Side) :=
  field A u s (fun a => .flip (field A v s (fun c => .flip (.leaf (.equal a c)))))

theorem match_code (P : Wire.Port F) (u v : Wire.Link X l) (s : Side) :
    matchAt (feed P) (eraseRow u) (eraseRow v) s =
    coded (Wire.field P u s (Wire.find P v s)) l := by
  apply field_code
  intro a
  rw [Wire.find,coded_flip]
  congr 1
  apply field_code
  intro c
  rfl

def projected (A : Input B d m t) (u : Link m t) (s : Side) :=
  Tree.flip (raw A .all (fun i =>
    .flip (.fork true (matchAt A u (some (.inl i)) s) (matchAt A (some (.inl i)) u s))))

theorem projected_code (P : Wire.Port F) (u : Wire.Link X l) (s : Side) :
    projected (feed P) (eraseRow u) s = coded (Wire.projected P u s) l := by
  rw [projected,Wire.projected,coded_flip]
  congr 1
  apply raw_plan
  intro a
  rw [coded_flip,Wire.matchSide,coded_both]
  exact congrArg Tree.flip (congrArg₂ (Tree.fork true) (match_code P u (some (.inl a)) s)
    (match_code P (some (.inl a)) u s))

def shifts (A : Input B d m t) (r : State m t) (z : Pair m) :=
  let v : Link m t := some (.inr (r.a,r.b,z))
  Tree.fork true (projected A v .pos) (projected A v .neg)

theorem shifts_code (P : Wire.Port F) (r : Wire.State X l) (z : Pair X.card) :
    shifts (feed P) (erase r) z = coded (Wire.allowedShift P r z) l := by
  let v : Wire.Link X l := some (.inr (r.a,r.b,z))
  exact congrArg₂ (Tree.fork true) (projected_code P v .pos) (projected_code P v .neg)

end Grid.Physical.Direct
