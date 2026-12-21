import VisitCells

namespace Andreev.Direct

variable {F : Type} [Field F] {d M : ℕ}

noncomputable def tourRead (hd : 0 < d) (p : Route d M) (u : Place d) :=
  if u.1.val = 0 then firstRead p u else traceRead hd u

def tourTest (e : Fin (M+1) ↪ F) (root : Fin M) (hd : 0 < d) (p : Route d M)
    (u : Place d) (x y : F) : Prop :=
  if u.1.val = 0 then firstTest e root p u x y
  else traceTest e hd (cityTarget d M) u x y

def tourPass (e : Fin (M+1) ↪ F) (root : Fin M) (hd : 0 < d) (p : Route d M)
    (f : Place d → F) : Prop :=
  ∀ u, tourTest e root hd p u (f u) (((tourRead hd p u).map f).sum)

theorem tour_neighbors (hd : 0 < d) (p : Route d M) (u v : Place d)
    (h : v ∈ tourRead hd p u) : Adjacent u v := by
  unfold tourRead at h
  split at h
  · exact first_neighbors p u v h
  · exact trace_neighbors hd u v (by assumption) h

theorem tour_pass (e : Fin (M+1) ↪ F) (root : Fin M) (hd : 0 < d) (p : Route d M)
    (f : Place d → F) :
    tourPass e root hd p f ↔ passFirst e root p f ∧ passTrace e hd (cityTarget d M) f := by
  constructor
  · intro test
    constructor <;> intro u h <;> simpa only [tourTest,tourRead,h,if_true,if_false] using test u
  · rintro ⟨first,rest⟩ u
    by_cases h : u.1.val = 0
    · simpa only [tourTest,tourRead,h,if_true] using first u h
    · simpa only [tourTest,tourRead,h,if_false] using rest u h

#print axioms tour_neighbors
#print axioms tour_pass

end Andreev.Direct
