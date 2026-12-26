import Grid.ScanAtoms

/-! A clause is queried by two literal scans. A forced cell creates
a singleton on the opposite side. The other clauses come from row
indices, with a possible change of coordinates. -/
namespace Grid.Scan
open Finset Succinct SuccinctCost
open Isolation (Term)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ℕ}
variable {X : Finset (Point ι)} {l : List (Raw ι B)}

structure LocalClause (ι : Type) where
  pos : All (Point ι)
  neg : All (Point ι)

def Reads (c : LocalClause ι) (t : Term (Point ι)) :=
  Hits c.pos (· ∈ t.pos) ∧ Hits c.neg (· ∈ t.neg)

def forceOn (x : Point ι) : LocalClause ι := ⟨fun _ => true,fun p => p x⟩
def forceOff (x : Point ι) : LocalClause ι := ⟨fun p => p x,fun _ => true⟩

theorem on_reads (x : Point ι) : Reads (forceOn x) ⟨∅,{x}⟩ := by
  simp [Reads,Hits,forceOn]

theorem off_reads (x : Point ι) : Reads (forceOff x) ⟨{x},∅⟩ := by
  simp [Reads,Hits,forceOff]

def displacement (r : Reg X l) : Family → Point ι
  | .translated => -r.zval
  | _ => 0

def localRow (r : Reg X l) (f : Family) (i : Ref X l) : LocalClause ι :=
  ⟨fun p => fields i .pos (fun x => p (x+displacement r f)),
   fun p => fields i .neg (fun x => p (x+displacement r f))⟩

theorem local_reads (r : Reg X l) (f : Family) (i : Ref X l) :
    Reads (localRow r f i) (translateRow (f.offset r.frame) (lookup (unpack i))) := by
  have he : displacement r f = f.offset r.frame := by cases f <;> rfl
  constructor <;> intro p <;>
    simp only [localRow,he,fields_hit,side,translateRow,shift,image_forall]

def clausesAll (d : Tape X l) (r : Reg X l) (f : Family) : All (LocalClause ι) :=
  fun p => fields r.t .pos (fun x => p (forceOn x)) &&
    (fields r.t .neg (fun x => p (forceOff x)) &&
      rowsAll d r f.source (fun i => p (localRow r f i)))

theorem clauses_hit (d : Tape X l) (r : Reg X l) (f : Family)
    (p : LocalClause ι → Bool) (P : Term (Point ι) → Prop)
    (h : ∀ c t, Reads c t → (p c = true ↔ P t)) :
    clausesAll d r f p = true ↔ eachClause r.frame f P := by
  have hc := (raw_correct d.listing).1
  rw [clausesAll,Bool.and_eq_true,Bool.and_eq_true,fields_hit,fields_hit,
    eachClause,each_iff hc,each_iff hc]
  refine and_congr ?_ (and_congr ?_ ?_)
  · exact forall_congr' fun x => forall_congr' fun _ => h _ _ (on_reads x)
  · exact forall_congr' fun x => forall_congr' fun _ => h _ _ (off_reads x)
  · exact rows_hit d r _ _ (fun i => P (translateRow (f.offset r.frame) (lookup i)))
      (fun i => h _ _ (local_reads r f i))

def inside (d : Tape X l) (r : Reg X l) (f : Family) (x : Point ι) :=
  contains (window d) x &&
    match f with
    | .translated => contains (window d) (x+r.zval)
    | _ => true

theorem inside_spec (d : Tape X l) (r : Reg X l) (f : Family) (x : Point ι) :
    inside d r f x = true ↔ x ∈ domain r.frame f := by
  cases f <;> simp [inside,contains_hit (window_hit d),domain,Family.eval,
    mem_shift,Reg.frame,Frame.decode,Reg.zval]

end Grid.Scan
