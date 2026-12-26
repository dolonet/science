import Grid.HornIteration

/-! The last scan checks the original signs in Horn mode and the
active complement in dual-Horn mode. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
open SignedHorn Implication
open Isolation (Term)

def finalP (Y A : Finset (Point (Fin d))) : Kind → Lit (Point (Fin d)) → Prop
  | .horn => fun u => if u.2 then u.1 ∈ A else u.1 ∉ A
  | .dualHorn => fun u =>
    if u.2 then u.1 ∈ Y ∧ u.1 ∉ A else (u.1 ∈ Y → u.1 ∈ A)

theorem final_equiv (Y A : Finset (Point (Fin d))) (C : Finset (Term (Point (Fin d))))
    (kind : Kind) :
    (∀ t ∈ C, ¬satisfiesAll (finalP Y A kind) t) ↔
      ∀ t ∈ convert Y C kind, ¬t.holds A := by
  cases kind with
  | horn => simp [satisfiesAll,finalP,convert,Term.holds,Finset.subset_iff,disjoint_left]
  | dualHorn =>
    rw [convert,dual,image_forall]
    constructor
    · intro h t ht he
      obtain ⟨ht,hp⟩ := mem_filter.mp ht
      exact h t ht ⟨fun x hx => ⟨hp hx,disjoint_left.mp he.2 hx⟩,
        fun _ hx hy => he.1 (mem_inter.mpr ⟨hx,hy⟩)⟩
    · rintro h t ht ⟨ha,hb⟩
      exact h t (mem_filter.mpr ⟨ht,fun x hx => (ha x hx).1⟩)
        ⟨fun x hx => hb x (mem_inter.mp hx).1 (mem_inter.mp hx).2,
         disjoint_left.mpr (fun x hx => (ha x hx).2)⟩

def finalCheck (F : Book D) (r : Reg X l) (f : Family) (v : Vec X) :
    Kind → Query X B 20
  | .horn => fun s x =>
    .lift (by decide) (invert (!s) (color F r f (atBit (X:=X) v) x))
  | .dualHorn => fun s x =>
    if s then .lift (by decide)
      (.both (active F r f x) (.flip (color F r f (atBit (X:=X) v) x)))
    else .lift (by decide)
      (alt (.flip (active F r f x)) (color F r f (atBit (X:=X) v) x))

def rounds (F : Book D) (r : Reg X l) (f : Family) :=
  (indexMachine F r f).fuel.val / 2

def result (F : Book D) (r : Reg X l) (f : Family) (kind : Kind) :=
  let v := iterate F r f kind (rounds F r f)
  noClause F r f (finalCheck F r f v kind)

variable {E : Tape (screen n) l}

theorem final_meaning (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family)
    (v : Vec (screen n)) (kind : Kind) :
    Meaning E (finalCheck F r f v kind) (finalP (domain r.frame f) (selected E r f v) kind) := by
  intro s x
  cases kind <;> cases s <;>
    simp only [finalCheck,finalP,selected,Bool.false_eq_true,if_false,if_true,lift_answer,
      invert_answer,alt_hit,both_answer,flip_answer,active_spec hn,or_iff_not_imp_left,
      not_not,← color_hit hn F r f]
  all_goals simp

theorem rounds_eq (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l) (f : Family) :
    rounds F r f = (domain r.frame f).card := by
  rw [rounds,index_machine]
  change (fuel F r f).val / 2 = _
  rw [fuel_spec hn F]
  omega

theorem result_eq (hn : ∀ i, 1 ≤ n i) (F : Book E) (r : Reg (screen n) l)
    (f : Family) (kind : Kind) :
    (result F r f kind).answer E =
      decideSat kind (domain r.frame f) (constraints r.frame f) := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [result]
  rw [no_clause hn F r f _ _ (final_meaning hn F r f _ _),
    each_clause_iff (raw_correct E.listing).1,final_equiv,iterate_spec hn,rounds_eq hn]
  cases kind <;> simp only [convert,decideSat,solveDual,SignedHorn.solve,decide_eq_true_eq,Term.holds]

end Grid.Physical
