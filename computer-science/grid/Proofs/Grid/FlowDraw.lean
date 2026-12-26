import Grid.FlowStream

/-! Running a stream of local witnesses. Repeated occurrences of the
same comparison may consume different witnesses. Stream suffixes are
passed on and are never examined by earlier calls. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}

def fallback (X : Finset (Point (Fin d))) : (e : Engine) → Witness X e
  | .plain | .horn _ => ()
  | .counterexample => fun _ => false
  | .path => ⟨[],by simp⟩

def takeOne (F : Book D) (b : Engine) (r : Reg X l) (f : Family) : ReaderStep (Witness X b)
  | [] => ((localCheck F r f b (fallback X b)).answer D,[])
  | v::s => ((localCheck F r f b v).answer D,s)

def Flow.draw (F : Book D) (b : Engine) : {i : ℕ} → Flow X l i → ReaderStep (Witness X b)
  | _, .ask r f => takeOne F b r f
  | _, .test p => ReaderStep.bit (p.answer D)
  | _, .branch w p q => ReaderStep.join w (p.draw F b) (q.draw F b)
  | _, .loop f _ p => ReaderStep.loop f (fun t => (p t).draw F b) _ le_rfl
  | _, .lift _ p => p.draw F b

theorem Flow.draw_exact (F : Book D) (b : Engine) (u : Leaf X l)
    (hu : ∀ r f, ReaderStep.Exact (takeOne F b r f) (u r f) 1) (p : Flow X l i) :
    ReaderStep.Exact (p.draw F b) (p.fixed D u) p.calls := by
  induction p with
  | ask _ _ => exact hu _ _
  | test _ => exact ReaderStep.exact_bit _
  | branch _ _ _ a c => exact ReaderStep.exact_join _ a c
  | @loop i m f _ p ih =>
    rw [draw,fixed,calls,← ReaderStep.total]
    exact ReaderStep.exact_loop _ _ _ _ ih _ _
  | lift _ _ ih => exact ih

theorem local_reads (hn : ∀ i, 1 ≤ n i) (F : Book E) (b : Engine) :
    ∃ u : Leaf (screen n) l, (∀ r f, u r f = true ↔ checker r.frame f b) ∧
      ∀ r f, ReaderStep.Exact (takeOne F b r f) (u r f) 1 := by
  obtain ⟨v,hv⟩ := maximal_policy E b
  refine ⟨query E b v,hv,?_⟩
  intro r f
  have hh : (∃ w, (localCheck F r f b w).answer E = true) ↔ query E b v r f = true := by
    simp only [local_eq hn,leaf_hit hn,hv]
  have hs (w) (h : (localCheck F r f b w).answer E = true) := hh.mp ⟨w,h⟩
  constructor
  · intro s
    cases s <;> exact hs _
  · by_cases h : query E b v r f = true
    · obtain ⟨w,hw⟩ := hh.mpr h
      exact ⟨[w],rfl,fun _ => by simp [takeOne,hw,h]⟩
    · let w := fallback (screen n) b
      have hw : (localCheck F r f b w).answer E = query E b v r f :=
        Bool.eq_iff_iff.mpr ⟨hs _,fun hx => (h hx).elim⟩
      exact ⟨[w],rfl,fun _ => by simp [takeOne,hw]⟩

end Grid.Physical
