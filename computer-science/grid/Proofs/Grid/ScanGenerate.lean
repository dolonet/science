import Grid.ScanBoolean

/-! Generating rows by rescanning the original terms. Both colours
must occur as projected sets. Empty projections need no special case. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

def sameField (u v : Ref X l) (s : Side) :=
  fields u s (contains (fields v s)) && fields v s (contains (fields u s))

theorem same_field (u v : Ref X l) (s : Side) : sameField u v s = true ↔
    side s (lookup (unpack u)) = side s (lookup (unpack v)) := by
  rw [sameField,Bool.and_eq_true,fields_hit,fields_hit]
  have hu : Hits (fields u s) (· ∈ side s (lookup (unpack u))) := fields_hit u s
  have hv : Hits (fields v s) (· ∈ side s (lookup (unpack v))) := fields_hit v s
  simp only [contains_hit hu,contains_hit hv]
  exact ⟨fun h => Subset.antisymm (fun _ => h.1 _) (fun _ => h.2 _),
    fun h => ⟨fun _ => h ▸ id,fun _ => h ▸ id⟩⟩

def found (u : Ref X l) (s : Side) :=
  existsAt (rawAll l) (fun i => sameField u (some (.inl i)) s)

theorem found_hit (u : Ref X l) (s : Side) : found u s = true ↔
    ∃ t ∈ prune (input l), side s (lookup (unpack u)) = side s t := by
  rw [found,existsAt,bnot_true,raw_hit]
  simp only [bnot_true,same_field]
  push_neg
  change (∃ i : RawIndex l, side s (lookup (unpack u)) = side s (fetch i).val) ↔ _
  rw [fetch_any l (fun t => side s (lookup (unpack u)) = side s t.val)]
  simp

def permitted (r : Reg X l) (z : Offset X) :=
  let v : Ref X l := some (.inr (r.a,r.b,z))
  found v .pos && found v .neg

theorem permitted_hit (r : Reg X l) (z : Offset X) : permitted r z = true ↔
    (∃ t ∈ prune (input l), shift (direct r.frame.a).pos (vector z) = t.pos) ∧
    (∃ t ∈ prune (input l), shift (direct r.frame.b).neg (vector z) = t.neg) := by
  simp [permitted,found_hit,side,unpack,lookup,Reg.frame]

def rowsAll (d : Tape X l) (r : Reg X l) : Source → All (Ref X l)
  | .input => fun p => rawAll l (fun i => p (some (.inl i)))
  | .proposed => fun p => offsetsAll d (fun z =>
      !permitted r z || p (some (.inr (r.a,r.b,z))))

theorem image_forall {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β)
    (P : β → Prop) : (∀ y ∈ S.image f, P y) ↔ ∀ x ∈ S, P (f x) := by
  constructor
  · intro h x hx
    exact h _ (mem_image_of_mem f hx)
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact h x hx

theorem rows_hit (d : Tape X l) (r : Reg X l) (s : Source)
    (p : Ref X l → Bool) (P : Address X (prune (input l)) → Prop)
    (h : ∀ i, p i = true ↔ P (unpack i)) :
    rowsAll d r s p = true ↔ ∀ i ∈ rowsAt r.frame s, P i := by
  cases s with
  | input =>
    simp only [rowsAll,raw_hit,h,rowsAt,image_forall,mem_univ,true_and,true_implies,
      forall_exists_index,forall_apply_eq_imp_iff₂]
    exact fetch_all l (fun i => P (some (.inl i)))
  | proposed =>
    simp only [rowsAll,offsets_hit,Bool.or_eq_true,bnot_true,or_iff_not_imp_left,
      not_not,h,permitted_hit,rowsAt,image_forall,mem_filter,mem_univ,true_and,
      decide_eq_true_eq,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    rfl

end Grid.Scan
