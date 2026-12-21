import GrowTable
import GrowLoop
import GenerateGraph

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (V i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {d : ∀ i, Numbering (D i)} {z : ∀ i, Numbering (K i)}
  {H : ∀ i, Graph (V i) (E i) (D i)} {c : ∀ i, K i}
  {U : ∀ i, V i → Finset (Option (K i))}
  {M : ∀ i, E i → Finset (Option (K i))}
  {p : ∀ i, E i × Option (K i)}

theorem GraphTime.insertTime (h : GraphTime x v e d H) (size : SizeTime x z)
    (hu : TestTime x (fun i => (v i).prod (z i).option) (fun i a => a.2 ∈ U i a.1))
    (hp : ValueTime x (fun i => (e i).prod (z i).option) p) :
    TestTime x (fun i => (v i).prod (z i).option)
      (fun i a => a.2 ∈ addEdge (H i) (U i) (p i) a.1) := by
  have src := h.src.apply h.verts (hp.fst size.option)
  have addr := hp.snd size.option
  refine TestTime.build _ (h.verts.prod size.option) ?_
  intro J B _ y s a env ha
  have sz := (size.pull s env).option
  have atV := (ha.fst sz).eq (src.pull s env)
  have atA := (ha.snd sz).eq (addr.pull s env)
  have old := (hu.pull s env).apply ha
  refine ((atV.truthAnd atA).truthOr old).congr (fun _ => rfl) ?_
  intro j
  by_cases hv : (a j).1 = (H (s j)).src (p (s j)).1 <;> simp [addEdge,hv]

theorem GraphTime.growOnce (h : GraphTime x v e d H) (field : FieldTime x z)
    (hc : ValueTime x z c) (nz : ∀ i, c i ≠ 0)
    (hu : TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ U i p.1))
    (hm : TestTime x (fun i => (e i).prod (z i).option) (fun i p => p.2 ∈ M i p.1)) :
    TestTime x (fun i => (v i).prod (z i).option)
      (fun i p => p.2 ∈ growStep ((e i).prod (z i).option) (H i) LEnd (REnd (c i))
        (M i) (U i) p.1) := by
  let active (i : I) := ∃ p, CanGrow (H i) LEnd (REnd (c i)) (U i) (M i) p
  have test := h.growTest field hc nz hu hm
  have count := h.edges.prod field.size.option
  refine (test.any count).truthCases ?_ ?_
  · let J := {i // active i}
    let s (j : J) := j.val
    have env := WordTime.self (fun j => x (s j))
    have step := (test.pull s env).first (count.pull s env) (fun j => j.property)
    have result := (h.pull s env).insertTime (field.size.pull s env) (hu.pull s env) step
    refine result.congr (fun _ => rfl) ?_
    intro j
    simp only [growStep, dif_pos j.property, s]
  · refine (hu.reindex Subtype.val).congr (fun _ => rfl) ?_
    intro j
    simp only [growStep,dif_neg j.property]

theorem GraphTime.growMany [∀ i, Fintype (V i)] [∀ i, Fintype (K i)]
    (h : GraphTime x v e d H) (field : FieldTime x z)
    (hc : ValueTime x z c) (nz : ∀ i, c i ≠ 0)
    (hu : TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ U i p.1))
    (hm : TestTime x (fun i => (e i).prod (z i).option) (fun i p => p.2 ∈ M i p.1)) :
    TestTime x (fun i => (v i).prod (z i).option)
      (fun i p => p.2 ∈ growState ((e i).prod (z i).option) (H i) LEnd (REnd (c i))
        (M i) (U i) (Fintype.card (V i) * Fintype.card (Option (K i))) p.1) := by
  refine TestTime.fold (h.verts.prod field.size.option) (h.verts.order.mul field.size.option.order)
    (fun i j p => p.2 ∈ growState ((e i).prod (z i).option) (H i) LEnd (REnd (c i))
      (M i) (U i) j p.1) hu ?_
  intro J B _ y s j env _pos state
  exact (h.pull s env).growOnce (field.pull s env) (hc.pull s env) (fun r => nz (s r))
    state (hm.pull s env)

#print axioms GraphTime.insertTime
#print axioms GraphTime.growOnce
#print axioms GraphTime.growMany

end Andreev.Bit
