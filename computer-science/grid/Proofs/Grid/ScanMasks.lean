import Grid.ScanVisits

/-! Mask tests use only input positions, Boolean conditions and a fixed
number of additions and subtractions. A move changes the queried address.
The universally quantified scan may visit the same address twice. -/
namespace Grid.Scan
open Finset Succinct
open Isolation (Term)
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {D : Finset (Term G)}

def side (s : Side) (t : Term G) := match s with
  | .pos => t.pos
  | .neg => t.neg

def register (r : Frame X D) : Slot → Address X D
  | .a => r.a.map Sum.inl
  | .b => r.b.map Sum.inl
  | .t => r.t
  | .u => r.u

def origin (a : Address X D) (s : Side) : Option ↥D :=
  match a with
  | none => none
  | some (.inl t) => some t
  | some (.inr (i,j,_)) => match s with | .pos => i | .neg => j

def delta (a : Address X D) : G :=
  match a with
  | some (.inr (_,_,z)) => vector z
  | _ => 0

theorem address_field (a : Address X D) (s : Side) :
    side s (lookup a) = shift (side s (direct (origin a s))) (delta a) := by
  rcases a with _|⟨t|⟨i,j,z⟩⟩ <;> cases s <;>
    simp [side,lookup,origin,direct,delta]

theorem register_at (r : Frame X D) (i : Slot) : lookup (register r i) = r.decode.i i := by
  cases i with
  | a => cases ha : r.a <;> simp [register,Frame.decode,ha,lookup,direct]
  | b => cases hb : r.b <;> simp [register,Frame.decode,hb,lookup,direct]
  | _ => rfl

def sourceMask (r : Frame X D) (i : Slot) (s : Side) :=
  side s (direct (origin (register r i) s))

theorem field_eq (r : Frame X D) (i : Slot) (s : Side) :
    Mask.eval r.decode (.field i s) = shift (sourceMask r i s) (delta (register r i)) := by
  rw [sourceMask,← address_field,register_at]
  cases s <;> rfl

theorem source_subset (hc : Clean X D) (r : Frame X D) (i : Slot) (s : Side) :
    sourceMask r i s ⊆ X := by
  unfold sourceMask
  cases origin (register r i) s with
  | none => cases s <;> exact empty_subset _
  | some t =>
    cases s with
    | pos => exact (hc _ t.property).1
    | neg => exact (hc _ t.property).2.1


def Mask.bit (r : Frame X D) (x : G) : Mask → Prop
  | .window => x ∈ X
  | .field i s => x - delta (register r i) ∈ sourceMask r i s
  | .union A B => bit r x A ∨ bit r x B
  | .inter A B => bit r x A ∧ bit r x B
  | .minus A B => bit r x A ∧ ¬bit r x B
  | .move A f => bit r (x - if f then r.decode.z else -r.decode.z) A

theorem bit_iff (r : Frame X D) (x : G) (A : Mask) :
    A.bit r x ↔ x ∈ A.eval r.decode := by
  induction A generalizing x with
  | field i s => rw [field_eq,mem_shift]; rfl
  | window => rfl
  | union A B ha hb => rw [Mask.bit,Mask.eval,mem_union,ha,hb]
  | inter A B ha hb => rw [Mask.bit,Mask.eval,mem_inter,ha,hb]
  | minus A B ha hb => rw [Mask.bit,Mask.eval,mem_sdiff,ha,hb]
  | move A f ha => rw [Mask.bit,Mask.eval,mem_shift,ha]

def Mask.forEach (r : Frame X D) (P : G → Prop) : Mask → Prop
  | .window => ∀ x : ↥X, P x.val
  | .field i s => ∀ x : ↥X, x.val ∈ sourceMask r i s → P (x.val + delta (register r i))
  | .union A B => forEach r P A ∧ forEach r P B
  | .inter A B => forEach r (fun x => B.bit r x → P x) A
  | .minus A B => forEach r (fun x => ¬B.bit r x → P x) A
  | .move A f => forEach r (fun x => P (x + if f then r.decode.z else -r.decode.z)) A

theorem each_iff (hc : Clean X D) (r : Frame X D) (P : G → Prop) (A : Mask) :
    A.forEach r P ↔ ∀ x ∈ A.eval r.decode, P x := by
  induction A generalizing P with
  | window => simp [Mask.forEach,Mask.eval,Frame.decode]
  | field i s =>
    rw [field_eq,Mask.forEach]
    simp only [shift,mem_image,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    exact ⟨fun h x hx => h ⟨x,source_subset hc r i s hx⟩ hx,fun h x hx => h _ hx⟩
  | union A B ha hb =>
    rw [Mask.forEach,Mask.eval,Finset.forall_mem_union,ha,hb]
  | inter A B ha _ => simp only [Mask.forEach,Mask.eval,ha,bit_iff,mem_inter,and_imp]
  | minus A B ha _ => simp only [Mask.forEach,Mask.eval,ha,bit_iff,mem_sdiff,and_imp]
  | move A f ha =>
    simp only [Mask.forEach,Mask.eval,ha,shift,mem_image,forall_exists_index,and_imp,
      forall_apply_eq_imp_iff₂]


/-- The projections at the current pair need only be counted once.
The empty list of placements vacuously passes the width test. -/
def widthAt (r : Frame X D) (k : Signed.Case) :=
  ∀ a ∈ rowsAt r .proposed,
    k.width ({lookup a} : Finset (Term G))

theorem width_iff (r : Frame X D) (k : Signed.Case) :
    widthAt r k ↔ k.width r.decode.proposal := by
  change _ ↔ k.width (Source.proposed.eval r.decode)
  rw [← lookup_rows]
  cases k with
  | two => simp [widthAt,Signed.Case.width,AtMost]
  | horn b => cases b <;>
      simp [widthAt,Signed.Case.width,SignedHorn.Narrow,SignedHorn.Horn,SignedHorn.DualHorn]
  | general => simp [widthAt,Signed.Case.width]

def Test.scan (r : Frame X D) : Test → Prop
  | .yes => True
  | .member A f => A.bit r (if f then r.decode.x+r.decode.z else r.decode.x)
  | .subset A B => A.forEach r (fun x => B.bit r x)
  | .apart A B => A.forEach r (fun x => ¬ B.bit r x)
  | .nonempty A => ¬ A.forEach r (fun _ => False)
  | .narrow k => widthAt r k
  | .equal A B => A.forEach r (fun x => B.bit r x) ∧ B.forEach r (fun x => A.bit r x)

theorem scan_iff (hc : Clean X D) (r : Frame X D) (t : Test) :
    t.scan r ↔ t.eval r.decode := by
  cases t with
  | yes => rfl
  | member _ _ => exact bit_iff ..
  | subset A B => simp [Test.scan,Test.eval,each_iff hc,bit_iff,Finset.subset_iff]
  | apart A B => simp [Test.scan,Test.eval,each_iff hc,bit_iff,disjoint_left]
  | nonempty A => simp [Test.scan,Test.eval,each_iff hc,Finset.Nonempty]
  | narrow k => exact width_iff ..
  | equal A B =>
    simp only [Test.scan,Test.eval,each_iff hc,bit_iff]
    exact ⟨fun h => Subset.antisymm (fun _ => h.1 _) (fun _ => h.2 _),
      fun h => ⟨fun _ => h ▸ id,fun _ => h ▸ id⟩⟩

end Grid.Scan
