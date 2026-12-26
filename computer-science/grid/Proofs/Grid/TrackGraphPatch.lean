import Grid.TrackGraphTape

/-! A write changes just one track's digit at its marker. A move
changes just that track's two marker bits and leaves all digits intact. -/
namespace Grid.TrackGraph

open Closed
variable {r W : ℕ}

def written (s : Store r) (l : Fin r) (b : Bool) : Store r :=
  s.replace l ((s.work l).extend.put b)

def moved (s : Store r) (l : Fin r) (d : Side) : Store r :=
  s.replace l (d.move (s.work l))

theorem packed_write (s : Store r) (l : Fin r) (b : Bool) (p : Fin W)
    (hp : p.val = position (s.work l)) :
    Function.update (packed s) p ((packed s p).digit l b) = packed (written s l b) := by
  funext j
  change Function.update (packed s) p ((packed s p).digit l b) j = packed (written s l b) j
  by_cases h : j = p
  · subst j
    rw [Function.update_same]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · by_cases hi : i = l
      · subst i; simp [packed,Letter.digit,written,write_digit,hp]
      · simp [packed,Letter.digit,written,Function.update,hi,Ne.symm hi]
    · by_cases hi : i = l
      · subst i; simp [packed,Letter.digit,written,write_position]
      · simp [packed,Letter.digit,written,Function.update,hi,Ne.symm hi]
  · rw [Function.update_noteq h]
    have he : j.val ≠ position (s.work l) := fun H => h (Fin.ext (H.trans hp.symm))
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · by_cases hi : i = l
      · subst i; simp [packed,written,write_digit,he]
      · simp [packed,written,Function.update,hi,Ne.symm hi]
    · by_cases hi : i = l
      · subst i; simp [packed,written,write_position]
      · simp [packed,written,Function.update,hi,Ne.symm hi]

theorem moved_bits (s : Store r) (l i : Fin r) (d : Side) :
    ((moved s l d).work i).bits = (s.work i).bits := by
  by_cases h : i = l
  · subst i; simp [moved]
  · simp [moved,Store.work_replace_other _ _ _ _ h]

theorem packed_move (s : Store r) (l : Fin r) (d : Side) (p j : Fin W)
    (hp : p.val = position (s.work l)) (hj : j.val = position (d.move (s.work l)))
    :
    Function.update (Function.update (packed s) p ((packed s p).mark l false)) j
      ((packed s j).mark l true) = packed (moved s l d) := by
  funext k
  by_cases H : k = j
  · subst k
    rw [Function.update_same]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · exact congrArg (fun t : List Bool => t.get? j.val) (moved_bits s l i d).symm
    · by_cases h : i = l
      · subst i; simp [packed,moved,Letter.mark,hj]
      · simp [packed,moved,Letter.mark,Function.update,h,Ne.symm h]
  · rw [Function.update_noteq H]
    have H' : k.val ≠ position (d.move (s.work l)) := fun e => H (Fin.ext (e.trans hj.symm))
    by_cases V : k = p
    · subst k
      rw [Function.update_same]
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · exact congrArg (fun t : List Bool => t.get? p.val) (moved_bits s l i d).symm
      · by_cases h : i = l
        · subst i; simp [packed,moved,Letter.mark,H']
        · simp [packed,moved,Letter.mark,Function.update,h,Ne.symm h]
    · rw [Function.update_noteq V]
      have V' : k.val ≠ position (s.work l) := fun e => V (Fin.ext (e.trans hp.symm))
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · exact congrArg (fun t : List Bool => t.get? k.val) (moved_bits s l i d).symm
      · by_cases h : i = l
        · subst i; simp [packed,moved,H',V']
        · simp [packed,moved,Function.update,h,Ne.symm h]

end Grid.TrackGraph
