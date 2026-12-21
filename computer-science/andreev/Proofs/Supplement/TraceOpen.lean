import TraceListing
import RoutePredicate
import SearchNumber
import TruthLoops

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K W : I → Type} [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)]
  {s cap : I → ℕ} {U : ∀ i, (W i → Bit) → (Fin (s i) → Bool) → Prop}
  {k : ∀ i, Numbering (K i)} {w : ∀ i, Numbering (W i)} {num : Numbering Bit}
  {t : ∀ i, TraceTable (K i) (W i) (s i) (cap i) (U i)}

/-- Read the opened table by checking the addressed switch, or the fixed cell
when there is no switch at the address. -/
theorem TraceListing.openRows (h : TraceListing x k w num t) (ks : SizeTime x k)
    {p : ∀ i, W i → Bit} (prog : MapTime x w (fun _ => num) p) :
    TestTime x (fun i => (k i).prod (k i)) (fun i a => a.2 ∈ (t i).rows (p i) a.1) := by
  refine TestTime.build _ (ks.prod ks) ?_
  intro J B _ y r a env cell
  have size := ks.pull r env
  have rows := cell.fst size
  have cols := cell.snd size
  have count := h.size.pull r env
  have hits : TestTime y (fun j => w (r j))
      (fun j v => (t (r j)).switch v = (a j).1) := by
    refine TestTime.build _ count ?_
    intro L C _ z f v localEnv pos
    have fromInput := localEnv.trans (env.reindex f)
    have addr := (h.switch.pull (r ∘ f) fromInput).apply (size.pull f localEnv) pos
    exact addr.eq (rows.pull f localEnv)
  have opens : TestTime y (fun j => w (r j))
      (fun j v => (t (r j)).switch v = (a j).1 ∧ (t (r j)).plane v (a j).2 = p (r j) v) := by
    refine TestTime.build _ count ?_
    intro L C _ z f v localEnv pos
    have fromInput := localEnv.trans (env.reindex f)
    have bitSize : SizeTime z (fun _ => num) := WordTime.fixed z (marks num.size)
    have plane := (h.plane.pull (r ∘ f) fromInput).apply (size.pull f localEnv)
      bitSize pos (cols.pull f localEnv)
    have setting := (prog.pull (r ∘ f) fromInput).apply bitSize pos
    exact ((hits.pull f localEnv).apply pos).truthAnd (plane.eq setting)
  have fixedCell := (h.cells.pull r env).apply cell
  refine ((opens.any count).truthOr ((hits.any count).truthNot.truthAnd fixedCell)).congr
    (fun _ => rfl) ?_
  intro j
  apply congrArg (fun q : Prop => [truthBit q])
  apply propext
  constructor
  · rintro (⟨v, hv, hp⟩ | ⟨miss, fixed⟩)
    · rw [← hv]
      exact ((t (r j)).control _ v _).mpr hp
    · rw [(t (r j)).fixed (p (r j)) 0 _ (fun v hv => miss ⟨v, hv⟩)]
      exact fixed
  · intro mem
    by_cases hit : ∃ v, (t (r j)).switch v = (a j).1
    · obtain ⟨v, hv⟩ := hit
      rw [← hv] at mem
      exact Or.inl ⟨v, hv, ((t (r j)).control _ v _).mp mem⟩
    · rw [(t (r j)).fixed (p (r j)) 0 _ (fun v hv => hit ⟨v, hv⟩)] at mem
      exact Or.inr ⟨hit, mem⟩

#print axioms Andreev.Bit.TraceListing.openRows

end Andreev.Bit
