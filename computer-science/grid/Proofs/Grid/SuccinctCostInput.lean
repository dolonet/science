import Grid.SuccinctCostLists

/-!
# Preprocessing a DNF given by literal lists

The input has a pair of lists per term. Either list may contain
repetitions, the two lists may overlap, and terms may repeat. The
parameter B bounds the dimension, number of cells, number of terms and
each list length. Their sum always suffices for explicitly listed data.
The mathematical denotation uses toFinset. The procedure itself uses
pack and views a duplicate-free list as a finite set at no extra cost.
-/
namespace Grid.SuccinctCost
open Finset Succinct
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}

structure Raw (ι : Type) (B : ℕ) where
  pos : List (Point ι)
  neg : List (Point ι)
  hp : pos.length ≤ B
  hn : neg.length ≤ B

def Raw.term (t : Raw ι B) : Term (Point ι) := ⟨t.pos.toFinset,t.neg.toFinset⟩
def input (l : List (Raw ι B)) := (l.map Raw.term).toFinset

abbrev Record (ι : Type) (B : ℕ) :=
  {t : Term (Point ι) // t.pos.card ≤ B ∧ t.neg.card ≤ B}

def Raw.record (t : Raw ι B) : Record ι B :=
  ⟨t.term,t.pos.toFinset_card_le.trans t.hp,t.neg.toFinset_card_le.trans t.hn⟩

noncomputable section
variable (h : Fintype.card ι ≤ B)

def unequal (x y : Point ι) : Test B 4 (x ≠ y) :=
  ((Test.samePoint h x 0 y).same (by rw [add_zero])).flip

def cells (l : List (Point ι)) : Finset (Point ι) × ℕ :=
  let p := pack (P:=fun _ => True) (fun _ => Test.yes B) (unequal h) l
  let nd := (pack_spec (P:=fun _ => True) (fun _ => Test.yes B) (unequal h) l).1
  (⟨p.1,Multiset.coe_nodup.mpr nd⟩,p.2)

theorem cells_eq (l : List (Point ι)) : (cells h l).1 = l.toFinset := by
  ext x
  simp only [cells,mem_mk,Multiset.mem_coe,List.mem_toFinset]
  rw [(pack_spec (P:=fun _ => True) (fun _ => Test.yes B) (unequal h) l).2.2]
  simp

def literalCost (B : ℕ) := 1+B*((B+4)^0+B*((B+4)^4+1)+4)

theorem cells_cost (l : List (Point ι)) (hl : l.length ≤ B) :
    (cells h l).2 ≤ literalCost B :=
  (pack_cost (P:=fun _ => True) (fun _ => Test.yes B) (unequal h) l hl).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)

def makeRecord (t : Raw ι B) : Record ι B × ℕ :=
  let p := cells h t.pos
  let q := cells h t.neg
  (⟨⟨p.1,q.1⟩,by
    simp only [p,q,cells_eq]
    exact t.record.property⟩,p.2+q.2+1)

theorem makeRecord_eq (t : Raw ι B) : (makeRecord h t).1 = t.record := by
  apply Subtype.ext
  exact Term.ext (cells_eq h _) (cells_eq h _)

def assemble : List (Raw ι B) → List (Record ι B) × ℕ
  | [] => ([],1)
  | t::l =>
    let r := makeRecord h t
    let s := assemble l
    (r.1::s.1,r.2+s.2+1)

theorem assemble_spec (l : List (Raw ι B)) :
    (assemble h l).1 = l.map Raw.record ∧
    (assemble h l).2 ≤ 1+l.length*(2*literalCost B+2) := by
  induction l with
  | nil => simp [assemble]
  | cons t l ih =>
    refine ⟨by simp only [assemble,ih.1,makeRecord_eq,List.map_cons],?_⟩
    have := cells_cost h t.pos t.hp
    have := cells_cost h t.neg t.hn
    simp only [assemble,makeRecord,List.length_cons]
    rw [Nat.succ_mul l.length]
    omega

def retain (t : Record ι B) : Test B 10 (Disjoint t.val.pos t.val.neg) :=
  Test.apart h t.property.1 t.property.2

def different (s t : Record ι B) : Test B 12 (s ≠ t) := by
  have p := Test.sameSet h s.property.1 t.property.1
  have q := Test.sameSet h s.property.2 t.property.2
  exact ((p.both q).same (show _ ↔ s=t from
    ⟨fun e => Subtype.ext (Term.ext e.1 e.2),fun e => by rw [e];exact ⟨rfl,rfl⟩⟩)).flip

def prepare (l : List (Raw ι B)) : Finset (Term (Point ι)) × ℕ :=
  let a := assemble h l
  let r := pack (retain h) (different h) a.1
  let nd := (pack_spec (retain h) (different h) a.1).1.map Subtype.val_injective
  (⟨r.1.map Subtype.val,Multiset.coe_nodup.mpr nd⟩,a.2+r.2+r.1.length)

theorem prepare_eq (l : List (Raw ι B)) :
    (prepare h l).1 = prune (input l) := by
  ext x
  simp only [prepare,mem_mk,Multiset.mem_coe,List.mem_map,prune,mem_filter,input,
    List.mem_toFinset,(assemble_spec h l).1]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨ht,hc⟩ := (pack_spec (retain h) (different h) _).2.2 t |>.mp ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    exact ⟨⟨w,hw,rfl⟩,hc⟩
  · rintro ⟨⟨t,ht,rfl⟩,hc⟩
    exact ⟨t.record,((pack_spec (retain h) (different h) _).2.2 _).mpr
      ⟨List.mem_map.mpr ⟨t,ht,rfl⟩,hc⟩,rfl⟩

def preparationCost (B : ℕ) :=
  1+B*(2*literalCost B+2)+(1+B*((B+4)^10+B*((B+4)^12+1)+4))+B

theorem prepare_bound (l : List (Raw ι B)) (hl : l.length ≤ B) :
    (prepare h l).2 ≤ preparationCost B := by
  have ha := (assemble_spec h l).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _)
  have he : (assemble h l).1.length ≤ B := by rw [(assemble_spec h l).1,List.length_map];exact hl
  have hf := (pack_cost (retain h) (different h) _ he).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ he) _)
  exact Nat.add_le_add (Nat.add_le_add ha hf)
    ((pack_spec (retain h) (different h) _).2.1.trans he)

end
end Grid.SuccinctCost
