import Grid.HornReason

/-! A dual-Horn row with a positive cell outside the active window
is discarded. Only the active negative cells become body variables. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
open SignedHorn Implication
open Isolation (Term)

def body (Y A : Finset (Point (Fin d))) : Kind → Lit (Point (Fin d)) → Prop
  | .horn => fun u => if u.2 then u.1 ∈ A else True
  | .dualHorn => fun u => if u.2 then u.1 ∈ Y else (u.1 ∈ Y → u.1 ∈ A)

def absent (x : Point (Fin d)) : Kind → Lit (Point (Fin d)) → Prop
  | .horn => fun u => if u.2 then True else u.1 ≠ x
  | .dualHorn => fun u => if u.2 then u.1 ≠ x else True

def convert (Y : Finset (Point (Fin d))) (C : Finset (Term (Point (Fin d)))) :
    Kind → Finset (Term (Point (Fin d)))
  | .horn => C
  | .dualHorn => dual Y C

theorem absent_horn (x : Point (Fin d)) (t : Term (Point (Fin d))) :
    ¬satisfiesAll (absent x .horn) t ↔ x ∈ t.neg := by
  simp [satisfiesAll,absent]

theorem absent_dual (x : Point (Fin d)) (t : Term (Point (Fin d))) :
    ¬satisfiesAll (absent x .dualHorn) t ↔ x ∈ t.pos := by
  simp [satisfiesAll,absent]

theorem trigger_equiv (Y A : Finset (Point (Fin d))) (C : Finset (Term (Point (Fin d))))
    (kind : Kind) (x : Point (Fin d)) :
    (∃ t ∈ C, triggers (body Y A kind) (absent x kind) t) ↔
      ∃ t ∈ convert Y C kind, t.pos ⊆ A ∧ x ∈ t.neg := by
  cases kind with
  | horn =>
    simp only [triggers,absent_horn]
    simp [satisfiesAll,body,convert,Finset.subset_iff]
  | dualHorn =>
    simp only [triggers,absent_dual,convert,dual,mem_image,mem_filter]
    constructor
    · rintro ⟨t,ht,⟨ha,hb⟩,hx⟩
      exact ⟨_,⟨t,⟨ht,fun y hy => ha y hy⟩,rfl⟩,
        fun y hy => hb y (mem_inter.mp hy).1 (mem_inter.mp hy).2,hx⟩
    · rintro ⟨_,⟨t,⟨ht,ha⟩,rfl⟩,hb,hx⟩
      exact ⟨t,ht,⟨fun _ hy => ha hy,fun _ hy hy' => hb (mem_inter.mpr ⟨hy,hy'⟩)⟩,hx⟩

def bodyTest (F : Book D) (r : Reg X l) (f : Family) (v : Fin X.card → Bool) :
    Kind → Query X B 20
  | .horn => fun s x =>
    if s then .lift (by decide) (color F r f v x) else .lift (by decide) (.bit true)
  | .dualHorn => fun s x =>
    if s then .lift (by decide) (active F r f x)
    else .lift (by decide) (alt (.flip (active F r f x)) (color F r f v x))

def excludeAt (j : Fin X.card) (kind : Kind) : Query X B 20 :=
  fun s x =>
    let check : Plan X B 20 := .lift (by decide) (.flip (eqArg x (cellArg j)))
    let yes : Plan X B 20 := .lift (by decide) (.bit true)
    match kind with
    | .horn => if s then yes else check
    | .dualHorn => if s then check else yes

variable {E : Tape (screen n) l}

theorem body_meaning (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family)
    (v : Fin (screen n).card → Bool) (kind : Kind) :
    Meaning E (bodyTest F r f v kind)
      (body (domain r.frame f) (assignment r.frame f (expandVector E v)) kind) := by
  intro s x
  cases kind <;> cases s <;>
    simp only [bodyTest,body,Bool.false_eq_true,if_false,if_true,lift_answer,
      alt_hit,flip_answer,color_hit hn,active_spec hn,or_iff_not_imp_left,not_not,bit_answer]

theorem exclude_meaning (hn : ∀ i, 1 ≤ n i) (E : Tape (screen n) l)
    (j : Fin (screen n).card) (kind : Kind) :
    Meaning E (excludeAt j kind) (absent (coords E j) kind) := by
  intro s x
  cases kind <;> cases s <;> simp [excludeAt,absent,lift_answer,bit_answer,
    flip_answer,eq_spec hn]

end Grid.Physical
